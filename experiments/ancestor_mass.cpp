#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr unsigned limit = 10'000'000;
    std::vector<unsigned> divisor_count(limit + 1);
    for (unsigned d = 1; d <= limit; ++d) {
        for (unsigned multiple = d; multiple <= limit; multiple += d) {
            ++divisor_count[multiple];
        }
    }

    std::vector<std::int64_t> ancestor_weight(limit + 1);
    std::int64_t total = 0, missing = 0, best_prefix = 0;
    unsigned next_on_orbit = 1, last_on_orbit = 0, sample = 100;
    std::cout << "limit,r,missing_weight,certified_prefix,best_prefix\n";
    for (unsigned n = 1; n <= limit; ++n) {
        unsigned jump = divisor_count[n];
        total += jump;
        ancestor_weight[n] += jump;
        if (n == next_on_orbit) {
            last_on_orbit = n;
            next_on_orbit = n + jump;
            missing = total - ancestor_weight[n];
            best_prefix = std::max(best_prefix, std::int64_t(n) - missing);
        }
        // Every proper ancestor of a vertex arrives via exactly one predecessor.
        if (n + jump <= limit) {
            ancestor_weight[n + jump] += ancestor_weight[n];
        }
        if (n == sample) {
            std::cout << n << ',' << last_on_orbit << ',' << missing << ','
                      << std::max<std::int64_t>(0, last_on_orbit - missing) << ','
                      << best_prefix << '\n';
            sample *= 10;
        }
    }
}
