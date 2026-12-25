// Search for outer k-planar graphs with many edges by simulated annealing.
// Usage: g++ -O3 -o outer_search outer_search.cpp && ./outer_search n k steps seed temperature
// Example: ./outer_search 24 8 60000000 1 0.8
// The result is a lower bound for the maximum number of edges, not a proof of optimality.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <utility>
#include <vector>
using namespace std;

int main(int argc, char** argv) {
  if (argc < 6) { puts("usage: outer_search n k steps seed temperature"); return 1; }
  int n = atoi(argv[1]), k = atoi(argv[2]);
  long long steps = atoll(argv[3]);
  mt19937_64 rng(atoi(argv[4]));
  double start = atof(argv[5]);
  uniform_real_distribution<double> uniform(0, 1);

  vector<pair<int, int>> chord;
  vector<vector<int>> id(n, vector<int>(n, -1));
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++) { id[a][b] = id[b][a] = chord.size(); chord.push_back({a, b}); }
  int m = chord.size();
  vector<vector<int>> crossing(m);
  for (int i = 0; i < m; i++)
    for (int j = 0; j < m; j++) {
      auto [a, b] = chord[i]; auto [c, d] = chord[j];
      if ((a < c && c < b && b < d) || (c < a && a < d && d < b)) crossing[i].push_back(j);
    }

  vector<char> used(m, 0);
  vector<int> count(m, 0);           // number of used chords that cross the chord
  int edges = 0, best = 0;
  long long excess = 0;              // sum of max(0, count - k) over the used chords
  auto toggle = [&](int i) {
    if (used[i]) {
      used[i] = 0; edges--; excess -= max(0, count[i] - k);
      for (int j : crossing[i]) { if (used[j] && count[j] > k) excess--; count[j]--; }
    } else {
      used[i] = 1; edges++; excess += max(0, count[i] - k);
      for (int j : crossing[i]) { count[j]++; if (used[j] && count[j] > k) excess++; }
    }
  };
  for (long long t = 0; t < steps; t++) {
    double temperature = start * (1 - (double)t / steps) + 1e-9, penalty = 0.3 + 0.9 * t / steps;
    double before = edges - penalty * excess;
    int i = rng() % m, j = -1;
    toggle(i);
    if (rng() % 2) {                 // move an edge: also toggle another chord at one of its ends
      int c = (rng() % 2) ? chord[i].first : chord[i].second, d = rng() % n;
      if (d != c && id[c][d] != i) { j = id[c][d]; toggle(j); }
    }
    double after = edges - penalty * excess;
    if (after >= before || uniform(rng) < exp((after - before) / temperature)) {
      if (excess == 0) best = max(best, edges);
    } else {
      if (j >= 0) toggle(j);
      toggle(i);
    }
  }
  printf("n = %d, k = %d: outer k-planar graph with %d edges\n", n, k, best);
}
