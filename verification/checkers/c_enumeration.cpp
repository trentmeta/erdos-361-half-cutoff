// Exact F(218) decision via outsider enumeration (generalises Agent 1's
// bound check from h<=14 to all h>=15; logic re-derived in REPORT.md).
//
// m=109, q=37, H=[72,109], |H|=38.  A safe counterexample has |A|=39.
// Write B=A∩H, C=A\H⊆[1,71], h=|H\A|.  Then |B|=38-h, |C|=h+1 exactly.
// Proven omission bound gives h>=15.  For each h, enumerate C, |C|=h+1,
// passing necessary conditions on Sigma(C) (subset sums):
//   * no sum in I=[2h+1,73-2h]      (pair matching in H, Lemma 2)
//   * no sum = 218                  (0 elements of B)
//   * <=h sums in [109,146]         (each forces a distinct hole in H)
//   * <=2h sums in [1,73]           (distinct pair sums of B; Agent 1 Lemma 3)
//   * multiples of 3 in C <= 25     (mult3 bound: >=11 of 36 multiples
//                                    omitted from A, so <=25 selected)
// Survivors get an exact B check: D=H\B, |D|=h, must contain forced holes
// {218-t: t in Sigma(C)∩[109,146]} and vertex-cover every pair {x,y}⊂H,
// x+y=218-t, t in Sigma(C)∩[1,74].  These conditions are also sufficient
// (a subset summing to 218 uses 0,1,2 elements of H: three smallest H
// elements sum to 219>218; the three cases are exactly the three checks).
// Any found A is rechecked by independent subset-sum DP in this program.
#include <bits/stdc++.h>
using namespace std;
const int M = 109, TARGET = 218, CMAX = 71;
int h_glob, s_glob;
vector<int> elems;
long long nodes = 0, survivors = 0;
bool found = false, timed_out = false;
double time_limit = 0;
chrono::steady_clock::time_point t0;
vector<int> solution;
using Bits = array<unsigned long long, 4>; // sums 0..255

Bits mask_I, mask_mid, mask_low;
Bits make_mask(int lo, int hi) {
    Bits m = {0, 0, 0, 0};
    for (int s = lo; s <= hi; ++s) m[s >> 6] |= 1ULL << (s & 63);
    return m;
}
int popcount_mask(const Bits& b, const Bits& mask) {
    int cnt = 0;
    for (int i = 0; i < 4; ++i) cnt += __builtin_popcountll(b[i] & mask[i]);
    return cnt;
}
bool dp_safe(const vector<int>& A) {
    vector<char> reach(TARGET + 1, 0);
    reach[0] = 1;
    for (int x : A)
        for (int s = TARGET - x; s >= 0; --s)
            if (reach[s]) reach[s + x] = 1;
    return !reach[TARGET];
}

// Exact B check via vertex-cover backtracking.
bool check_B(const vector<int>& C, const Bits& sigma) {
    vector<int> H;
    for (int x = 72; x <= 109; ++x) H.push_back(x);
    set<int> forced;
    for (int t = 109; t <= 146; ++t)
        if ((sigma[t >> 6] >> (t & 63)) & 1ULL) forced.insert(TARGET - t);
    if ((int)forced.size() > h_glob) return false;
    vector<pair<int,int>> edges;
    set<int> hset(H.begin(), H.end());
    for (int t = 1; t <= 74; ++t) if ((sigma[t >> 6] >> (t & 63)) & 1ULL)
        for (int x : H) {
            int y = TARGET - t - x;
            if (hset.count(y) && x < y) edges.emplace_back(x, y);
        }
    int budget = h_glob - (int)forced.size();
    vector<int> verts;
    for (int x : H) if (!forced.count(x)) verts.push_back(x);
    // branch on uncovered edge; choose endpoint into D
    function<bool(set<int>&, int)> vc = [&](set<int>& D, int bud) -> bool {
        for (auto& e : edges) {
            if (!D.count(e.first) && !D.count(e.second)) {
                if (bud == 0) return false;
                D.insert(e.first);
                if (vc(D, bud - 1)) return true;
                D.erase(e.first);
                D.insert(e.second);
                if (vc(D, bud - 1)) return true;
                D.erase(e.second);
                return false;
            }
        }
        // all covered; fill D arbitrarily to size h
        for (int x : verts) {
            if ((int)D.size() >= h_glob) break;
            D.insert(x);
        }
        vector<int> A = C;
        for (int x : H) if (!D.count(x)) A.push_back(x);
        sort(A.begin(), A.end());
        if ((int)A.size() == 39 && dp_safe(A)) { solution = A; return true; }
        return false;
    };
    set<int> D = forced;
    return vc(D, budget);
}

void dfs(int idx, int chosen, int mult3cnt, const Bits& sigma, vector<int>& C) {
    if (found || timed_out) return;
    ++nodes;
    if ((nodes & 0x3FFFFF) == 0 && time_limit > 0) {
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (el > time_limit) { timed_out = true; return; }
    }
    if (chosen == s_glob) {
        ++survivors;
        if (check_B(C, sigma)) found = true;
        return;
    }
    if (idx >= (int)elems.size()) return;
    if (chosen + ((int)elems.size() - idx) < s_glob) return;
    int x = elems[idx];
    // include x
    if (!(x % 3 == 0 && mult3cnt >= 25)) {
        Bits ns = sigma;
        int ws = x >> 6, bs = x & 63;
        for (int i = 3; i >= 0; --i) {
            unsigned long long v = 0;
            int src = i - ws;
            if (src >= 0) {
                v = sigma[src] << bs;
                if (bs && src > 0) v |= sigma[src - 1] >> (64 - bs);
            }
            ns[i] |= v;
        }
        bool ok = !((ns[TARGET >> 6] >> (TARGET & 63)) & 1ULL)
            && popcount_mask(ns, mask_I) == 0
            && popcount_mask(ns, mask_mid) <= h_glob
            && popcount_mask(ns, mask_low) <= 2 * h_glob;
        if (ok) {
            C.push_back(x);
            dfs(idx + 1, chosen + 1, mult3cnt + (x % 3 == 0), ns, C);
            C.pop_back();
            if (found || timed_out) return;
        }
    }
    // exclude x
    dfs(idx + 1, chosen, mult3cnt, sigma, C);
}

int main(int argc, char** argv) {
    int h = 15;
    bool descending = true;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--h") h = atoi(argv[++i]);
        else if (a == "--time-limit") time_limit = atof(argv[++i]);
        else if (a == "--ascending") descending = false;
        else { cerr << "unknown arg " << a << "\n"; return 2; }
    }
    h_glob = h; s_glob = h + 1;
    int ilo = 2 * h + 1, ihi = 73 - 2 * h;
    for (int x = 1; x <= CMAX; ++x)
        if (!(ilo <= x && x <= ihi)) elems.push_back(x);
    if (descending) reverse(elems.begin(), elems.end());
    mask_I = (ilo <= ihi) ? make_mask(ilo, ihi) : Bits{0,0,0,0};
    mask_mid = make_mask(109, 146);
    mask_low = make_mask(1, 73);
    Bits sigma = {1ULL, 0, 0, 0};
    vector<int> C;
    t0 = chrono::steady_clock::now();
    dfs(0, 0, 0, sigma, C);
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "h=" << h << " |C|=" << s_glob << " |B|=" << 38 - h
         << " order=" << (descending ? "desc" : "asc")
         << " nodes=" << nodes << " survivors=" << survivors
         << " seconds=" << fixed << setprecision(3) << el << " ";
    if (timed_out) cout << "RESULT=TIMEOUT_UNRESOLVED\n";
    else if (found) {
        cout << "RESULT=FOUND_SAFE_39 A=[";
        for (size_t i = 0; i < solution.size(); ++i)
            cout << (i ? "," : "") << solution[i];
        cout << "] dp_recheck_safe=" << dp_safe(solution) << "\n";
    } else cout << "RESULT=NONE_FOR_THIS_h\n";
    return 0;
}
