// Count adjacent pairs certified by their first common crossing of a height.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    std::vector<int> cuts{10000, 100000, 1000000, 10000000};
    const auto benchmarks = cuts.size();
    for (int n = 1000000; n <= 2000000; n += 10000) cuts.push_back(n);
    const int ceiling = 2 * *std::max_element(cuts.begin(), cuts.end());
    std::vector<int> tau(ceiling), label(ceiling + 1);
    for (int d = 1; d < ceiling; ++d)
        for (int n = d; n < ceiling; n += d)
            ++tau[n];

    auto unresolved = [&](int cut, int height) {
        label[height] = height;
        for (int n = height - 1; n > 0; --n) {
            const int next = n + tau[n];
            label[n] = next >= height ? next : label[next];
        }
        int count = 0;
        for (int n = 1; n < cut; ++n)
            count += label[n] != label[n + 1];
        return count;
    };
    std::cout << "N F_at_N first_cert_height F_at_cert window_length first_all_height\n";
    int passed = 0;
    for (std::size_t index = 0; index < cuts.size(); ++index) {
        const int cut = cuts[index];
        const int target = cut / 2;
        const int peak = *std::max_element(tau.begin(), tau.begin() + cut);
        std::vector<int> freq(peak + 1);
        for (int n = 0; n < cut; ++n) ++freq[tau[n]];

        auto witness = [&](int missing) {
            std::int64_t excess = 0, above = 0;
            for (int length = peak; length >= 0; --length) {
                if (target + std::int64_t(length) * (missing + 1) + excess < cut)
                    return length;
                above += freq[length];
                excess += above;
            }
            return -1;
        };
        if (index >= benchmarks) {
            const int missing = unresolved(cut, cut);
            const int length = witness(missing);
            passed += length >= 0;
            if (cut == 1190000 && length >= 0) {
                std::int64_t cost = 0;
                for (int d = length + 1; d <= peak; ++d)
                    cost += std::int64_t(d - length) * freq[d];
                std::cout << "example N F L excess budget = " << cut << ' ' << missing << ' '
                          << length << ' ' << cost << ' '
                          << target + std::int64_t(length)*(missing+1) + cost << '\n';
            }
            continue;
        }
        auto first_height = [&](bool require_all) {
            auto success = [&](int h) {
                const int f = unresolved(cut, h);
                return require_all ? f == 0 : witness(f) >= 0;
            };
            int lo = cut, hi = 2 * cut;
            if (!success(hi)) return -1;
            while (lo < hi) {
                const int mid = lo + (hi - lo) / 2;
                if (success(mid)) hi = mid;
                else lo = mid + 1;
            }
            return lo;
        };
        const int cert = first_height(false);
        const int f = cert < 0 ? -1 : unresolved(cut, cert);
        std::cout << cut << ' ' << unresolved(cut,cut) << ' ' << cert << ' ' << f
                  << ' ' << (cert < 0 ? -1 : witness(f)) << ' ' << first_height(true) << '\n';
    }
    std::cout << "same-height certificates on grid: " << passed << "/" << cuts.size()-benchmarks << '\n';
}
