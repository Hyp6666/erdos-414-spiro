// Exact whole-prefix checks using segmented Eratosthenes sieves.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

using Wide = unsigned __int128;
constexpr Wide Y = Wide{1} << 64;
constexpr std::uint64_t old_root = std::uint64_t{1} << 32;
constexpr unsigned primes[] = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};

// Among numbers with any specified exponent multiset, the smallest assigns
// the largest exponents to the smallest primes.
unsigned max_divisors(Wide limit, std::size_t i, unsigned max_exp, Wide n, unsigned count) {
    unsigned best = count;
    if (i == sizeof(primes)/sizeof(primes[0])) return best;
    for (unsigned e = 1; e <= max_exp && n <= limit/primes[i]; ++e) {
        n *= primes[i];
        best = std::max(best, max_divisors(limit, i+1, e, n, count*(e+1)));
    }
    return best;
}

unsigned jump_bound(Wide limit) {
    Wide primorial = 1;
    for (auto p : primes) primorial *= p;
    assert(primorial > limit && limit < (Wide{1} << 65));
    return max_divisors(limit, 0, 64, 1, 1);
}

struct Counts { std::vector<int> tau, singles; };

Counts divisor_data(Wide low, Wide high, std::uint64_t root) {
    assert(Wide(65537)*65537 > root);
    assert(root*Wide(root) <= high && Wide(root+1)*(root+1) > high);
    const int size = static_cast<int>(high-low+1);
    std::vector<Wide> rest(size);
    std::vector<int> tau(size,1), singles(size,0);
    for (int i=0; i<size; ++i) rest[i] = low+i;
    auto remove_prime = [&](std::uint64_t p) {
        const auto r = static_cast<std::uint64_t>(low % p);
        for (std::uint64_t i = r ? p-r : 0; i < static_cast<unsigned>(size); i+=p) {
            unsigned e=0;
            do { rest[i]/=p; ++e; } while (rest[i]%p==0);
            tau[i] *= e+1;
            singles[i] += e==1;
        }
    };
    remove_prime(2);
    std::vector<bool> base(65537,true);
    std::vector<unsigned> odd;
    for (unsigned p=3;p<=65536;p+=2) {
        if (!base[p]) continue;
        odd.push_back(p);
        for (std::uint64_t n=std::uint64_t(p)*p;n<=65536;n+=2*p) base[n]=false;
    }
    constexpr int block=1<<18;
    std::vector<unsigned char> composite(block);
    for (std::uint64_t start=3; start<=root; start+=2*block) {
        const auto end=std::min<std::uint64_t>(start+2*block,root+1);
        std::fill(composite.begin(),composite.end(),0);
        for (std::uint64_t p : odd) {
            if (p*p>=end) break;
            auto n=std::max(p*p,((start+p-1)/p)*p);
            if (n%2==0) n+=p;
            for (auto j=(n-start)/2; j<(end-start+1)/2; j+=p) composite[j]=1;
        }
        for (auto n=start;n<end;n+=2)
            if (!composite[(n-start)/2]) remove_prime(n);
    }
    for (int i=0;i<size;++i)
        if (rest[i]>1) { tau[i]*=2; ++singles[i]; }

    return {std::move(tau), std::move(singles)};
}

int main(int argc, char** argv) {
    const bool synchronizing = argc == 2 && std::string(argv[1]) == "sync";
    if (argc != 1 && !synchronizing) return 2;
    const auto root = old_root + (synchronizing ? 65 : 0);
    const Wide S = Wide(root) * root;
    const int bound = jump_bound(S);
    const Wide low = S - (synchronizing ? 32768 : 0) - bound + 1;
    const Wide high = S + 70000;
    const auto [tau, singles] = divisor_data(low, high, root);
    const int size = static_cast<int>(tau.size());
    const int square=static_cast<int>(S-low), cut=square+65536;
    std::vector<int> label(cut+1);
    label[cut]=cut;
    for (int n=cut-1;n>=0;--n) {
        const int next=n+tau[n];
        label[n]=next<cut ? label[next] : next;
    }
    std::set<int> endpoints;
    if (synchronizing) {
        const int t = square - 32768;
        int overshoot = 0;
        for (int n=0; n<t; ++n) overshoot = std::max(overshoot, n+tau[n]-t);
        for (int n=0; n<t+8192; ++n) endpoints.insert(label[n]-square);
        std::cout << "max divisor count = " << bound
                  << "\nmaximum entry offset = " << overshoot
                  << "\nfirst crossings of the entire band:";
        for (int offset : endpoints) std::cout << ' ' << offset;
        std::cout << '\n';
        assert(overshoot <= 8191 && endpoints == std::set<int>{65817});
        const int target = square+1265;
        std::vector<bool> hits(target+1);
        hits[target] = true;
        for (int i=target-1; i>=0; --i)
            hits[i] = i+tau[i] <= target && hits[i+tau[i]];
        assert(std::all_of(hits.begin(), hits.begin()+t+8192, [](bool b){return b;}));
        std::cout << "common vertex for the entire band: square + 1265\n";
        return 0;
    }
    for (int n=0;n<=square;++n) endpoints.insert(label[n]-square);
    assert((endpoints==std::set<int>{65542,65563,65592}));
    std::cout << "crossings for Y-2 and Y-1: " << label[square-2]-square << ' '
              << label[square-1]-square << '\n';
    int a=square+65542,b=square+65592;
    int left_steps=0,right_steps=0;
    while (a!=b) {
        assert(a<size && b<size);
        if (a<b) { a+=tau[a]; ++left_steps; }
        else { b+=tau[b]; ++right_steps; }
    }
    int rich=0,linked=0;
    for (int n=square-65535; n<=square; ++n) {
        if (singles[n]<2) continue;
        ++rich;
        linked+=label[n]==label[n+1];
    }
    std::cout << "max divisor count = " << bound << "\nfirst crossings from whole band:";
    for (int x : endpoints) std::cout << ' ' << x;
    std::cout << "\neven merge offset and counts = " << a-square << ' ' << left_steps << ' '
              << right_steps << "\nrich and linked = " << rich << ' ' << linked << '\n';
}
