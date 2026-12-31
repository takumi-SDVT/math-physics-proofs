# Independent Audit of the F5 Group-Count Construction

## Verdict

The F5 group-count construction is **rigorously true as stated**. For every tuple of distinct primes $p_1, p_2, p_3, p_4, p_5 > 19$ satisfying

$$
p_1 = 4a_1 + 1,\quad p_2 = 6a_2 + 1,\quad p_3 = 12a_3 + 1,\quad p_4 = 12a_4 + 1,\quad p_5 = 4a_5 + 1,
$$


and $p_i \nmid (p_j - 1)$ for all $i \neq j$, there exist infinitely many odd integers $n = u \left(\prod_{i=1}^5 p_i\right) R_1^4 R_2^4 R_3^4$ whose exact number of isomorphism classes of groups of order $n$ is

$$
\mathrm{gnu}(n) = 9410 + 323a_1 + 76a_2 + 38a_3 + 136a_4 + 68a_5.
$$

No fatal gap, overlooked nonsplit extension, missed non-elementary kernel action, or extra diagonal-automorphism orbit was found. Every step is proved independently below, without relying on unverified external theorem text, and corroborated by an independent symbolic and Smith-normal-form orbit verification script (`f5_audit_verify.py`, raw log `f5_audit_verify_log.txt`).

## 1. Existence of $u, R_1, R_2, R_3$ and Independence of CRT Choices

### 1.1 Auxiliary actor prime $u$ and cyclicity of order $A$

Since $p_1, \dots, p_5 > 19$ are distinct primes, $\gcd(3, p_i) = 1$ for all $i$, so the moduli $\{3, p_1, p_2, p_3, p_4, p_5\}$ are pairwise coprime. The congruence system

$$
u \equiv 1 \pmod 3, \qquad u \equiv 2 \pmod{p_i} \quad (1 \le i \le 5)
$$


defines a unique residue class modulo $3\prod_{i=1}^5 p_i$ that is coprime to the modulus (as $p_i$ is odd, $\gcd(2, p_i) = 1$). By Dirichlet's theorem on primes in arithmetic progressions, there are infinitely many primes $u > \max_{1 \le i \le 5} p_i$ in this class.

Set $A = u \prod_{i=1}^5 p_i$. Then $A$ is odd and squarefree. For every pair of distinct prime divisors $q, q' \mid A$:

* If $q, q' \in \{p_1, \dots, p_5\}$, then $q \nmid (q' - 1)$ by hypothesis.

* If $q = u$ and $q' = p_i$, then $u > p_i > p_i - 1 > 0$, so $u \nmid (p_i - 1)$.

* If $q = p_i$ and $q' = u$, then $u - 1 \equiv 1 \pmod{p_i}$, so $p_i \nmid (u - 1)$.

Hence $\gcd(A, \varphi(A)) = 1$. By Hölder's theorem (1893) on groups of squarefree order (or directly by induction on the number of prime factors using Burnside's $p$-complement theorem), **every group of order** $A$ **is cyclic (**$C_A$**)**.

### 1.2 Kernel primes $R_1, R_2, R_3$

The prescribed multiplicative orders $\mathrm{ord}_p(R_j)$ are:

| Actor $p$ | $\mathrm{ord}_p(R_1)$ | $\mathrm{ord}_p(R_2)$ | $\mathrm{ord}_p(R_3)$ | 
| ----- | ----- | ----- | ----- | 
| $p_1 = 4a_1 + 1$ | $2$ | $>4$ | $>4$ | 
| $p_2 = 6a_2 + 1$ | $3$ | $3$ | $>4$ | 
| $p_3 = 12a_3 + 1$ | $3$ | $4$ | $>4$ | 
| $p_4 = 12a_4 + 1$ | $4$ | $>4$ | $3$ | 
| $p_5 = 4a_5 + 1$ | $4$ | $>4$ | $4$ | 
| $u \equiv 1 \pmod 3$ | $>4$ | $>4$ | $3$ | 

Additionally, we require $R_1 > A$, $R_2 > A R_1^4$, $R_3 > A R_1^4 R_2^4$, and $\mathrm{ord}_{R_i}(R_j) > 4$ whenever $i < j$.

Every congruence is simultaneously realizable:

* For each required finite order $d \in \{2, 3, 4\}$ modulo $p \in \{p_1, \dots, p_5, u\}$, the hypothesis guarantees $d \mid (p - 1)$, so $\mathbb{F}_p^\times$ (which is cyclic of order $p - 1$) contains $\varphi(d) \ge 1$ elements of exact order $d$.

* For each entry requiring order $> 4$ modulo a prime $q \in \{p_1, \dots, p_5, u, R_1, R_2\}$, we have $q > 19$ (in fact $q \ge 7$ already suffices), so any primitive root modulo $q$ has order $q - 1 \ge 22 > 4$.

* Choosing $R_1$ first via CRT modulo $A$ + Dirichlet gives infinitely many primes $R_1 > A$; then CRT modulo $A R_1$ + Dirichlet gives infinitely many primes $R_2 > A R_1^4$; then CRT modulo $A R_1 R_2$ + Dirichlet gives infinitely many primes $R_3 > A R_1^4 R_2^4$.

Thus $n = A R_1^4 R_2^4 R_3^4$ is odd and exists (in infinitely many ways) for every allowed tuple $(p_1, \dots, p_5)$.

### 1.3 Why $\mathrm{gnu}(n)$ is completely independent of the CRT choices

There are two potential sources of dependence on the CRT choices:

1. **Choice of residue of order** $d \in \{2, 3, 4\}$ **modulo** $p$**:** For $d = 2$, $-1 \bmod p$ is unique. For $d = 3$ or $d = 4$, there are $\varphi(d) = 2$ elements of order $d$ in $\mathbb{F}_p^\times$, namely $r$ and $r^{-1}$. Because $\mathbb{F}_p^\times$ is cyclic, it has a *unique* subgroup of order $d$, so $\langle r \rangle = \langle r^{-1} \rangle$. Consequently, whenever an actor $p$ is shared between kernels $j$ and $k$ with degrees $d_j, d_k$, the subgroup $\langle R_j \bmod p, R_k \bmod p \rangle \le \mathbb{F}_p^\times$ is always the unique subgroup of order $\mathrm{lcm}(d_j, d_k)$, regardless of which of the $\varphi(d_j)$ and $\varphi(d_k)$ residues were chosen.

2. **Choice of residue of order** $> 4$**:** Any residue with $\mathrm{ord}_q(R_j) > 4$ satisfies $q \nmid (R_j^h - 1)$ for all $h \in \{1, 2, 3, 4\}$, which uniformly forces $q \nmid \vert{}\mathrm{Aut}(P_j)\vert{}$ for every group $P_j$ of order $R_j^4$.

Therefore, $\mathrm{gnu}(n)$ depends *only* on the table of orders (and hence only on $a_1, \dots, a_5$), never on which specific residues or primes $u, R_1, R_2, R_3$ are chosen.

## 2. Exhaustion of All Groups of Order $n$

Let $G$ be **any** finite group of order $n = A R_1^4 R_2^4 R_3^4$.

### 2.1 Sylow tower and solvability

1. Let $P_3 \in \mathrm{Syl}_{R_3}(G)$. By Sylow's theorem, $n_{R_3}(G) \mid A R_1^4 R_2^4$ and $n_{R_3}(G) \equiv 1 \pmod{R_3}$. Since $R_3 > A R_1^4 R_2^4$, we must have $n_{R_3}(G) = 1$, so $P_3 \trianglelefteq G$ is characteristic.

2. In $G/P_3$ (of order $A R_1^4 R_2^4$), $n_{R_2}(G/P_3) \mid A R_1^4 < R_2$ and $n_{R_2}(G/P_3) \equiv 1 \pmod{R_2}$, so the Sylow $R_2$-subgroup $\bar{P}_2$ is normal in $G/P_3$.

3. In $(G/P_3)/\bar{P}_2$ (of order $A R_1^4$), $n_{R_1} \mid A < R_1$, so the Sylow $R_1$-subgroup $\bar{P}_1$ is normal in $(G/P_3)/\bar{P}_2$.

4. The remaining top quotient has order $A$, hence is isomorphic to $C_A$.

Thus $G$ has a normal series whose factors are $P_3, P_2, P_1, C_A$ (three $p$-groups and one cyclic group). In particular, $G$ **is explicitly solvable** (no appeal to Feit–Thompson is needed).

### 2.2 Vanishing of cross-actions between $P_1, P_2, P_3$

Recall the standard consequence of Burnside's Basis Theorem (P. Hall's theorem on $\mathrm{Aut}(P)$): for any finite $R$-group $P$ of order $R^4$ with Frattini quotient $P/\Phi(P) \cong \mathbb{F}_R^d$ ($1 \le d \le 4$), the kernel of the natural homomorphism $\mathrm{Aut}(P) \to \mathrm{Aut}(P/\Phi(P)) \cong \mathrm{GL}_d(\mathbb{F}_R)$ is an $R$-group. Hence every prime $q \neq R$ dividing $\vert{}\mathrm{Aut}(P)\vert{}$ must divide

$$
\vert{}\mathrm{GL}_d(\mathbb{F}_R)\vert{} = R^{\binom{d}{2}} \prod_{h=1}^d (R^h - 1),
$$


which occurs if and only if $\mathrm{ord}_q(R) \in \{1, 2, 3, 4\}$ (and in fact $\mathrm{ord}_q(R) \le d$).

* Let $N_{23} \trianglelefteq G$ be the preimage of $\bar{P}_2$. Since $\gcd(\vert{}P_3\vert{}, \vert{}P_2\vert{}) = 1$, $N_{23} = P_3 \rtimes P_2$ by Schur–Zassenhaus. Because $\mathrm{ord}_{R_2}(R_3) > 4$, $R_2 \nmid \vert{}\mathrm{Aut}(P_3)\vert{}$, so the conjugation action $P_2 \to \mathrm{Aut}(P_3)$ is trivial. Therefore $N_{23} = P_3 \times P_2$, making $P_2$ characteristic in $N_{23} \trianglelefteq G$, hence $P_2 \trianglelefteq G$.

* Let $K \trianglelefteq G$ be the preimage of $\bar{P}_1$. Then $K = (P_3 \times P_2) \rtimes P_1$. Since $\mathrm{ord}_{R_1}(R_2) > 4$ and $\mathrm{ord}_{R_1}(R_3) > 4$, we have $R_1 \nmid \vert{}\mathrm{Aut}(P_2)\vert{}$ and $R_1 \nmid \vert{}\mathrm{Aut}(P_3)\vert{}$, so $P_1$ centralizes both $P_2$ and $P_3$.

Hence $K = P_1 \times P_2 \times P_3$ is the unique (characteristic) Hall $\{R_1, R_2, R_3\}$-subgroup of $G$, and each $P_j$ is characteristic in $G$.

### 2.3 Exact semidirect-product classification (no nonsplit groups)

Since $\gcd(\vert{}K\vert{}, \vert{}G/K\vert{}) = \gcd(R_1^4 R_2^4 R_3^4, A) = 1$ and $G$ is solvable, the Schur–Zassenhaus / Hall theorem guarantees that $G$ splits as $G = K \rtimes_\phi H$ with $H \cong C_A$, and **all complements** $H$ **to** $K$ **in** $G$ **are conjugate in** $G$. No nonsplit extensions exist.

Now suppose $G = K \rtimes_\phi C_A$ and $G' = K' \rtimes_{\phi'} C_A$ are isomorphic via $f : G \xrightarrow{\sim} G'$.

* Because $P_j$ is the unique Sylow $R_j$-subgroup of $G$, $f(P_j) = P_j'$ for each $j \in \{1, 2, 3\}$. Thus the isomorphism types $([P_1], [P_2], [P_3])$ are invariants of $G$, and we may take $P_j' = P_j$, $K' = K$.

* Since $f(C_A)$ and $C_A$ are both complements to $K$ in $G'$, there exists $k \in K$ conjugating $f(C_A)$ onto $C_A$. Replacing $f$ by $\mathrm{Inn}(k) \circ f$ yields an isomorphism $\tilde{f}: G \to G'$ preserving both $K$ and $C_A$.

* Restricting $\tilde{f}$ gives $\alpha = (\alpha_1, \alpha_2, \alpha_3) \in \mathrm{Aut}(K) = \prod_{j=1}^3 \mathrm{Aut}(P_j)$ (each $P_j$ being characteristic in $K$) and $\beta \in \mathrm{Aut}(C_A) = \prod_{p \mid A} \mathrm{Aut}(C_p)$ such that
  

  $$
  \phi' = \mathrm{Inn}(\alpha) \circ \phi \circ \beta^{-1},
  $$

  
  i.e., $\phi_j'(h) = \alpha_j \circ \phi_j(\beta^{-1}(h)) \circ \alpha_j^{-1}$ simultaneously for $j = 1, 2, 3$.

Conversely, every such $(\alpha, \beta)$ defines an isomorphism $(x, h) \mapsto (\alpha(x), \beta(h))$ from $K \rtimes_\phi C_A$ to $K \rtimes_{\phi'} C_A$.

**Conclusion of Section 2:** Isomorphism classes of groups of order $n$ are in exact bijection with triples of isomorphism types $([P_1], [P_2], [P_3])$ together with orbits of action triples $(\phi_1, \phi_2, \phi_3) \in \prod_{j=1}^3 \mathrm{Hom}(C_A, \mathrm{Aut}(P_j))$ under independent conjugation by $\prod_{j=1}^3 \mathrm{Aut}(P_j)$ and diagonal precomposition by $\mathrm{Aut}(C_A) \cong \prod_{p \mid A} \mathbb{F}_p^\times$.

## 3. Local Single-Actor Menu via Independent Lazard Proof

Fix a single kernel prime $R > 19$ and a single actor prime $p > 19$ with $R > p$. Every group $P$ of order $R^4$ has nilpotency class $c \le 3 < R$: if $P$ is non-abelian, $\vert{}Z(P)\vert{} \ge R$, so $\vert{}P/Z(P)\vert{} \le R^3$; if $\vert{}P/Z(P)\vert{} = R^2$ then $c = 2$, and if $\vert{}P/Z(P)\vert{} = R^3$ then $\vert{}(P/Z(P))/Z(P/Z(P))\vert{} \le R^2$ is abelian so $c \le 3$.

Because $c < R$, the **Lazard correspondence** (see e.g. Cicalò–de Graaf–Vaughan-Lee 2012) is an isomorphism of categories between finite $R$-groups of order $R^4$ and finite Lie rings of order $R^4$, canonically identifying $\mathrm{Aut}_{\mathrm{Grp}}(P) \cong \mathrm{Aut}_{\mathrm{Lie}}(L)$. Moreover, for any prime $R \ge 5$, there are exactly $\mathrm{gnu}(R^4) = 15$ isomorphism classes of groups of order $R^4$ (Hölder 1893; Eick 2024).

Let $C_p = \langle g \rangle$ act nontrivially on a Lie ring $L$ of order $R^4$. Since $\gcd(p, R) = 1$, the central idempotent $e = \frac{1}{p}\sum_{x \in C_p} x \in \mathbb{Z}_R[C_p]$ splits the additive abelian $R$-group $L$ as a $C_p$-module:

$$
L = T \oplus U, \qquad T = L^{C_p}, \quad U = [L, C_p], \quad U^{C_p} = 0.
$$


Because $C_p$ acts by Lie ring automorphisms, $T$ is a Lie subring, $[T, U] \subseteq U$, and every simple $\mathbb{F}_R[C_p]$-composition factor of $U$ has dimension $d = \mathrm{ord}_p(R)$ over $\mathbb{F}_R$.

### 3.1 Case $d > 4$

No nontrivial $\mathbb{F}_R[C_p]$-module has dimension $\le 4$, so $U = 0$. Only the $15$ trivial actions exist.

### 3.2 Case $d = 2$ ($p = 4a + 1$, so $R \equiv -1 \pmod p$)

Every nontrivial irreducible $\mathbb{F}_R[C_p]$-module $V_\chi$ has dimension $2$, with eigenvalues $\{\zeta, \zeta^R\} = \{\zeta, \zeta^{-1}\}$ for $\zeta = \chi(g) \in \mathbb{F}_{R^2}^\times$ of order $p$. In particular, $\det(g|_{V_\chi}) = 1$, so $C_p$ acts trivially on $\Lambda^2(V_\chi)$. Since $U \neq 0$ and every composition factor of $U$ has order $R^2$, we have $|U| \in \{R^2, R^4\}$.

**Subcase A:** $|U| = R^4$**,** $T = 0$**.**
The $R$-torsion $U[R]$ is a nonzero $C_p$-submodule of $U$, so $|U[R]| \in \{R^2, R^4\}$.

* *If* $U \cong C_R^4$ *(elementary abelian):* Suppose $[U, U] \neq 0$. By nilpotency $Z(L) \neq 0$; being $C_p$-invariant with $T = 0$ and $Z(L) \neq L$, we must have $|Z(L)| = R^2$, so $L/Z(L) \cong V_\chi$ is $2$-dimensional irreducible. The Lie bracket induces a $C_p$-equivariant map $\Lambda^2(L/Z(L)) \to Z(L)$. Since $C_p$ acts trivially on $\Lambda^2(V_\chi)$ while $Z(L)^{C_p} = 0$, this map is zero, contradicting $[U, U] \neq 0$. Hence $L = U \cong C_R^4$ is abelian.
  Decompose $U = V_{\chi_1} \oplus V_{\chi_2}$. Up to $\mathrm{GL}_4(\mathbb{F}_R)$-conjugacy, the action is uniquely determined by the unordered multiset $\{\{\pm c_1\}, \{\pm c_2\}\}$ of elements in the cyclic group $H = \mathbb{F}_p^\times / \{\pm 1\}$ of order $(p - 1)/2 = 2a$. Scaling by $\mathrm{Aut}(C_p) = \mathbb{F}_p^\times$ normalizes the first element to $1 \in H$, leaving the ratio $r = c_2 / c_1 \in H$ up to inversion $r \leftrightarrow r^{-1}$ (from swapping the two blocks and rescaling). In the cyclic group $H$ of even order $2a$, inversion has $2$ fixed points ($r = 1$ and the unique element of order $2$) and $(2a - 2)/2 = a - 1$ pairs $\{r, r^{-1}\}$, yielding $a + 1$ **classes**.

* *If* $U \cong C_{R^2}^2$ *(non-elementary):* Then $L$ is generated over $\mathbb{Z}$ by two elements $e_1, e_2$, so $[L, L]$ is a cyclic $\mathbb{Z}$-module (generated by $[e_1, e_2]$). Any nonzero cyclic $R$-subgroup has $1$-dimensional $\mathbb{F}_R$-composition factors, which is impossible inside $U$ (where $T = 0$ forces all composition factors to have dimension $2$). Hence $[L, L] = 0$, so $L \cong C_{R^2}^2$ is abelian.
  The reduction map $\mathrm{Aut}(C_{R^2}^2) = \mathrm{GL}_2(\mathbb{Z}/R^2\mathbb{Z}) \to \mathrm{GL}_2(\mathbb{F}_R)$ is surjective with kernel an $R$-group (order $R^4$). Because $p \nmid (R - 1)$ and $p \mid (R^2 - 1)$, a Sylow $p$-subgroup of $\mathrm{GL}_2(\mathbb{F}_R)$—and hence of $\mathrm{GL}_2(\mathbb{Z}/R^2\mathbb{Z})$—is cyclic (embedded in a Singer cycle $\mathbb{F}_{R^2}^\times$). By Sylow's theorem, all subgroups of order $p$ in $\mathrm{Aut}(C_{R^2}^2)$ are conjugate, and $\mathrm{Aut}(C_p)$ acts transitively on their generators, yielding **1 class**.

**Subcase B:** $|U| = R^2$**,** $|T| = R^2$**.**
Here $U \cong \mathbb{F}_R^2$ is irreducible, and $T \in \{C_R^2, C_{R^2}\}$.

* Any Lie ring of order $R^2$ is abelian, so $[T, T] = 0$.

* For any $t \in T$, $\mathrm{ad}(t)|_U \in \mathrm{End}_{\mathbb{F}_R[C_p]}(U) \cong \mathbb{F}_{R^2}$ is a nilpotent element of a field (by Schur's lemma and nilpotency of $L$), so $\mathrm{ad}(t)|_U = 0$, giving $[T, U] = 0$.

* Because $R U = 0$, we have $[U, U] \subseteq L[R] = T[R] \oplus U$. The bracket induces a $C_p$-equivariant map $\Lambda^2(U) \to T[R] \oplus U$. Since $C_p$ acts trivially on $\Lambda^2(U)$ and $U^{C_p} = 0$, we must have $[U, U] \subseteq T[R]$. Conversely, since $[T, T] = [T, U] = 0$, every linear map $\Lambda^2(U) \to T[R]$ satisfies the Jacobi identity and defines a valid class-$\le 2$ Lie ring.

There are $4$ combinations of $(T, [U, U])$, each yielding **1 class** modulo $\mathrm{Aut}_{\mathrm{Lie}}(L) \times \mathrm{Aut}(C_p)$ (as $\mathrm{GL}_2(\mathbb{F}_R)$ has a unique conjugacy class of order-$p$ subgroups, and $\mathrm{Aut}(T)$ acts transitively on the nonzero elements of $T[R]$, so any scalar factor $\lambda \in \mathbb{F}_R^\times$ arising on $\Lambda^2(U)$ from intertwining two $C_p$-actions on $U$ is absorbed by an automorphism of $T$):

1. $T = C_R^2, [U, U] = 0$: elementary abelian $C_R^4$ with 1 irreducible block + 2D trivial (**1 class**, bringing the elementary abelian total to $a + 2$).

2. $T = C_R^2, [U, U] \neq 0$: $P \cong H(R) \times C_R$ (extraspecial of order $R^3$, exponent $R$, times $C_R$) (**1 class**).

3. $T = C_{R^2}, [U, U] = 0$: $P \cong C_{R^2} \times C_R^2$ (**1 class**).

4. $T = C_{R^2}, [U, U] \neq 0$: central extension $1 \to C_{R^2} \to P \to C_R^2 \to 1$ with $[P, P] = R Z(P)$ (**1 class**).

Summing Subcases A and B gives $(a + 2) + 4 = a + 6$ nontrivial classes, so

$$
\mathrm{gnu}(R^4 p) = 15 + a + 6 = 21 + a = 15 + \frac{p + 23}{4},
$$


in exact agreement with Eick–Moede (2018) / GAP `SOTGrps` (`SOTRec.NumberGroupsP4Q`).

### 3.3 Case $d = 3$ and Case $d = 4$

* **If** $d = 4$**:** Every nontrivial composition factor of $U$ has order $R^4$, so $T = 0$ and $U \cong \mathbb{F}_R^4$ is simple. Since $Z(L) \neq 0$ is a $C_p$-submodule of $U$, $Z(L) = U$, so $L \cong C_R^4$ is abelian. A Sylow $p$-subgroup of $\mathrm{GL}_4(\mathbb{F}_R)$ has order $(R^4 - 1)_p$ and is cyclic (in a Singer cycle $\mathbb{F}_{R^4}^\times$), giving **1 nontrivial class** ($\mathrm{gnu}(R^4 p) = 16$).

* **If** $d = 3$**:** $|U| = R^3$, $|T| = R$, so $U \cong \mathbb{F}_R^3$ is simple and $T \cong \mathbb{F}_R$, making the additive group $L = T \oplus U \cong C_R^4$ elementary abelian. Again $[T, T] = 0$ and $[T, U] = 0$ (by Schur's lemma + nilpotency). For $[U, U]$, the eigenvalues of $g \in C_p$ on $U \otimes \bar{\mathbb{F}}_R$ are $\{\zeta, \zeta^R, \zeta^{R^2}\}$, where $1 + R + R^2 \equiv 0 \pmod p$ (since $R^3 \equiv 1$ and $R \not\equiv 1 \pmod p$). Thus the eigenvalues of $g$ on $\Lambda^2(U) \otimes \bar{\mathbb{F}}_R$ are
  

  $$
  \{\zeta^{1+R}, \zeta^{R+R^2}, \zeta^{R^2+1}\} = \{\zeta^{-R^2}, \zeta^{-1}, \zeta^{-R}\}.
  $$

  
  Because $p$ is odd and $p \nmid R$, none of these eigenvalues equals $1$, so $\mathrm{Hom}_{\mathbb{F}_R[C_p]}(\Lambda^2(U), T) = 0$. Moreover, $-1 \not\equiv R^k \pmod p$ for any $k \in \{0, 1, 2\}$ (since $\mathrm{ord}_p(R) = 3$ is odd), so $\Lambda^2(U) \not\cong U$ as $C_p$-modules (and $[U, U] = U$ would also contradict nilpotency of $L$). Hence $[U, U] = 0$, so $L \cong C_R^4$ is abelian. A Sylow $p$-subgroup of $\mathrm{GL}_4(\mathbb{F}_R)$ has order $(R^3 - 1)_p$ and is cyclic (in $\mathbb{F}_{R^3}^\times \hookrightarrow \mathrm{GL}_3(\mathbb{F}_R) \hookrightarrow \mathrm{GL}_4(\mathbb{F}_R)$), giving **1 nontrivial class** ($\mathrm{gnu}(R^4 p) = 16$).

## 4. Multiple Actors on One Kernel and Diagonal $\mathrm{Aut}(C_A)$ Orbit Counting

For an action $\phi = (\phi_1, \phi_2, \phi_3) : C_A \to \prod_{j=1}^3 \mathrm{Aut}(P_j)$, define the **support** on kernel $j$ by $S_j = \{p \mid A : \phi_j|_{C_p} \neq 1\}$. Because each $P_j$ is characteristic in $G$ and each $C_p$ is the unique Sylow $p$-subgroup of $G/K$, the triple of supports $(S_1, S_2, S_3)$ is an isomorphism invariant of $G$.

### 4.1 Exhaustive determination of admissible supports $(S_1, S_2, S_3)$

Suppose $S_j$ contains a prime $p$ with $d = \mathrm{ord}_p(R_j) \in \{3, 4\}$. Restricting $\phi_j$ to $C_p$ already forces $P_j \cong C_{R_j}^4$ by Section 3.3.

* **If** $d = 4$**:** $C_p$ acts irreducibly on $\mathbb{F}_{R_j}^4$, so by Schur's lemma its centralizer in $\mathrm{GL}_4(\mathbb{F}_{R_j})$ is the Singer cycle $\mathbb{F}_{R_j^4}^\times$ (cyclic of order $R_j^4 - 1$). Every other prime $q \in S_j$ must commute with $C_p$, hence embeds in $\mathbb{F}_{R_j^4}^\times$, which requires $q \mid (R_j^4 - 1)$, i.e., $\mathrm{ord}_q(R_j) \in \{1, 2, 4\}$. Thus $d = 3$ is excluded, while any subset of degree-$2$ and degree-$4$ primes is allowed—and all of them act inside the **same** cyclic Singer subgroup $\mathbb{F}_{R_j^4}^\times$! In particular, when $p_1$ (degree $2$) coexists with $p_4$ or $p_5$ (degree $4$) on $P_1$, $C_{p_1}$ is forced to be the unique subgroup of order $p_1$ in $\mathbb{F}_{R_1^4}^\times$ (acting as $V_\eta \oplus V_\eta$ with ratio $r = 1$); none of the other $a_1 + 5$ degree-$2$ actions commute with a degree-$4$ actor.

* **If** $d = 3$**:** $P_j = U_3 \oplus T_1$ with $U_3$ irreducible and $T_1$ trivial. The centralizer of $C_p$ in $\mathrm{GL}_4(\mathbb{F}_{R_j})$ is $\mathbb{F}_{R_j^3}^\times \times \mathbb{F}_{R_j}^\times$. Since every actor has $\mathrm{ord}_q(R_j) \ge 2$ (no actor has $d = 1$), any commuting $q \in S_j$ acts trivially on $T_1$ and must divide $R_j^3 - 1$, forcing $\mathrm{ord}_q(R_j) = 3$. Thus $d = 2$ and $d = 4$ are excluded, while multiple degree-$3$ primes act inside the **same** cyclic subgroup $\mathbb{F}_{R_j^3}^\times$ on $U_3$ and trivially on $T_1$.

Therefore, the admissible supports are exhaustively:

* $S_1$ **(11 supports):** $\emptyset$, $\{p_1\}$; degree-3 sector $\{p_2\}, \{p_3\}, \{p_2, p_3\}$; degree-4 sector $\{p_4\}, \{p_5\}, \{p_4, p_5\}, \{p_1, p_4\}, \{p_1, p_5\}, \{p_1, p_4, p_5\}$.

* $S_2$ **(3 supports):** $\emptyset, \{p_2\}, \{p_3\}$.

* $S_3$ **(5 supports):** $\emptyset, \{u\}, \{p_4\}, \{u, p_4\}, \{p_5\}$.

This yields $11 \times 3 \times 5 = 165$ admissible support triples $(S_1, S_2, S_3)$.

### 4.2 Structural key: at most one shared actor per triple

Inspecting the 165 triples:

* $S_2 \cap S_3 = \emptyset$ always.

* $S_1 \cap S_2 \subseteq \{p_2, p_3\}$, and since $|S_2| \le 1$, $|S_1 \cap S_2| \le 1$.

* $S_1 \cap S_3 \subseteq \{p_4, p_5\}$, and since $S_3$ contains at most one of $p_4, p_5$, $|S_1 \cap S_3| \le 1$.

* Moreover, $S_1 \cap S_2 \neq \emptyset$ forces $S_1$ into the degree-3 sector, whereas $S_1 \cap S_3 \neq \emptyset$ forces $S_1$ into the degree-4 sector; these are disjoint.

Hence, for **every** admissible triple $(S_1, S_2, S_3)$, **at most one prime** $p \in \{p_2, p_3, p_4, p_5\}$ **acts nontrivially on two kernels**, and no prime acts on all three.

### 4.3 Complete diagonal $\mathrm{Aut}(C_A)$ orbit count

Fix any admissible triple $(S_1, S_2, S_3)$.

* Every kernel $j$ with $S_j = \emptyset$ contributes an independent factor of $15$.

* If $S_1 = \{p_1\}$, $p_1$ is private to $P_1$, contributing an independent factor of $a_1 + 6$.

* Every remaining active kernel $j$ has $P_j \cong C_{R_j}^4$ and a faithful homomorphism $\phi_j : C_{S_j} \to \mathbb{F}_{R_j^{d_j}}^\times \hookrightarrow \mathrm{GL}_4(\mathbb{F}_{R_j})$, where $d_j \in \{3, 4\}$ is the unique degree of the irreducible block $U_{d_j}$.

All Singer cycles $\mathbb{F}_{R_j^{d_j}}^\times \le \mathrm{GL}_{d_j}(\mathbb{F}_{R_j})$ are conjugate, and the normalizer of $\mathbb{F}_{R_j^{d_j}}^\times$ in $\mathrm{GL}_{d_j}(\mathbb{F}_{R_j})$ is $\Gamma\mathrm{L}_1(\mathbb{F}_{R_j^{d_j}}) = \mathbb{F}_{R_j^{d_j}}^\times \rtimes \mathrm{Gal}(\mathbb{F}_{R_j^{d_j}}/\mathbb{F}_{R_j})$. Since $\mathbb{F}_{R_j^{d_j}}^\times$ is abelian, conjugation by $\mathrm{GL}_4(\mathbb{F}_{R_j})$ on faithful homomorphisms $\phi_j : C_{S_j} \to \mathbb{F}_{R_j^{d_j}}^\times$ reduces **precisely** to the simultaneous Frobenius action $F_j$ sending the tuple of character exponents $(x_p^{(j)})_{p \in S_j} \in \prod_{p \in S_j} \mathbb{F}_p^\times$ to $(R_j x_p^{(j)})_{p \in S_j}$.

Thus, on the active irreducible kernels $J \subseteq \{1, 2, 3\}$, the isomorphism classes are the orbits of the abelian group

$$
G_{\mathrm{act}} = \left(\prod_{j \in J} \langle F_j \rangle\right) \times \left(\prod_{p \in \bigcup_{j \in J} S_j} \mathbb{F}_p^\times\right)
$$


acting multiplicatively on the finite abelian group

$$
X = \prod_{j \in J} \prod_{p \in S_j} \mathbb{F}_p^\times.
$$


The number of orbits is the exact subgroup index $[X : \mathrm{Im}(G_{\mathrm{act}} \to X)]$.

1. **Elimination of private primes:** Every prime $q$ appearing in only one $S_j$ has its factor $\mathbb{F}_q^\times \le \mathrm{Aut}(C_A)$ acting transitively on the single coordinate $x_q^{(j)}$ and trivially on all other coordinates. Modding out by $\prod_{q \text{ private}} \mathbb{F}_q^\times$ collapses every private coordinate to a point **without imposing any relation on the Frobenius generators** $F_j$ (any Frobenius shift $x_q^{(j)} \mapsto R_j x_q^{(j)}$ is absorbed by $c_q = R_j^{-1} \bmod q$).

2. **No shared prime:** If no prime is shared between two active kernels, all coordinates are private, so the index is $1$.

3. **One shared prime** $p$ **on kernels** $j$ **and** $k$**:** After eliminating all private coordinates, the quotient of $X$ is $\mathbb{F}_p^\times \times \mathbb{F}_p^\times = \{(x_p^{(j)}, x_p^{(k)})\}$, and the remaining generators map to:

   * $c_p \in \mathbb{F}_p^\times \mapsto (c_p, c_p)$ (diagonal),

   * $F_j \mapsto (R_j \bmod p, 1)$,

   * $F_k \mapsto (1, R_k \bmod p)$.
     Passing to the ratio $r = x_p^{(k)} / x_p^{(j)} \in \mathbb{F}_p^\times$ mods out the diagonal $\mathbb{F}_p^\times$ and sends $F_j, F_k$ to $R_j^{-1} \bmod p$ and $R_k \bmod p$. The quotient group is therefore
     

     $$
     \mathbb{F}_p^\times \Big/ \langle R_j \bmod p, R_k \bmod p \rangle,
     $$

     
     whose exact order (since $\mathbb{F}_p^\times$ is cyclic) is
     

     $$
     \frac{p - 1}{\mathrm{lcm}(d_j, d_k)}.
     $$

Evaluating this for the four possible shared primes gives:

* $p_2$ on $(P_1, P_2)$ with $(d_1, d_2) = (3, 3)$: $(6a_2)/\mathrm{lcm}(3, 3) = 2a_2$.

* $p_3$ on $(P_1, P_2)$ with $(d_1, d_2) = (3, 4)$: $(12a_3)/\mathrm{lcm}(3, 4) = a_3$.

* $p_4$ on $(P_1, P_3)$ with $(d_1, d_3) = (4, 3)$: $(12a_4)/\mathrm{lcm}(4, 3) = a_4$.

* $p_5$ on $(P_1, P_3)$ with $(d_1, d_3) = (4, 4)$: $(4a_5)/\mathrm{lcm}(4, 4) = a_5$.

### 4.4 Summation over all 165 support triples

For unshared kernels, $P_2$ has $15 + 1 + 1 = 17$ classes and $P_3$ has $15 + 1 + 1 + 1 + 1 = 19$ classes. Summing by $S_1$-sector:

* $S_1 = \emptyset$**:** $15 \times 17 \times 19 = 4845$.

* $S_1 = \{p_1\}$**:** $(a_1 + 6) \times 17 \times 19 = 1938 + 323a_1$.

* $S_1$ **degree-3 sector** (times $19$ for unshared $P_3$):

  * $S_1 = \{p_2\}$: $P_2$ contributes $15 + 2a_2 + 1 = 16 + 2a_2$.

  * $S_1 = \{p_3\}$: $P_2$ contributes $15 + 1 + a_3 = 16 + a_3$.

  * $S_1 = \{p_2, p_3\}$: $P_2$ contributes $15 + 2a_2 + a_3$.

  * Subtotal: $19 \times (47 + 4a_2 + 2a_3) = 893 + 76a_2 + 38a_3$.

* $S_1$ **degree-4 sector** (times $2$ for $p_1$ absent/present, times $17$ for unshared $P_2$):

  * $S_1 \cap \{p_4, p_5\} = \{p_4\}$: $P_3$ contributes $15 + 1 + a_4 + a_4 + 1 = 17 + 2a_4$.

  * $S_1 \cap \{p_4, p_5\} = \{p_5\}$: $P_3$ contributes $15 + 1 + 1 + 1 + a_5 = 18 + a_5$.

  * $S_1 \cap \{p_4, p_5\} = \{p_4, p_5\}$: $P_3$ contributes $15 + 1 + a_4 + a_4 + a_5 = 16 + 2a_4 + a_5$.

  * Subtotal: $34 \times (51 + 4a_4 + 2a_5) = 1734 + 136a_4 + 68a_5$.

Grand total:

$$
\mathrm{gnu}(n) = (4845 + 1938 + 893 + 1734) + 323a_1 + 76a_2 + 38a_3 + 136a_4 + 68a_5 = 9410 + 323a_1 + 76a_2 + 38a_3 + 136a_4 + 68a_5.
$$

## 5. Computational Verification Summary

The companion script `f5_audit_verify.py` (with raw output in `f5_audit_verify_log.txt`) independently verified:

1. Exact symbolic expansion of all four sectors to $9410 + 323a_1 + 76a_2 + 38a_3 + 136a_4 + 68a_5$.

2. Explicit construction of valid prime tuples $(p_1, \dots, p_5) > 19$ with $p_i \nmid (p_j - 1)$, auxiliary prime $u > \max p_i$, and concrete prime $R_1 > A$ satisfying all modular-order constraints.

3. Exact Smith Normal Form computation of $[X : \mathrm{Im}(G_{\mathrm{act}} \to X)]$ summed across all $165$ support triples for $4$ valid prime tuples and multiple distinct CRT residue choices (confirming both exact agreement with the formula and complete CRT-choice independence).

4. Brute-force orbit enumeration of $\mathrm{Aut}(C_R^4) \times \mathrm{Aut}(C_{p_1})$ for $d = 2$ confirming $a_1 + 2$ elementary abelian classes, plus direct eigenvalue verification of $\mathrm{Hom}_{C_p}(\Lambda^2(U), T) = 0$ and $\mathrm{Hom}_{C_p}(\Lambda^2(U), U) = 0$ across $42$ degree-3 pairs $(p, R \bmod p)$.

## Answer to the question asked

**Yes.** For every allowed tuple of distinct primes $p_1, p_2, p_3, p_4, p_5 > 19$ satisfying $p_1 = 4a_1 + 1$, $p_2 = 6a_2 + 1$, $p_3 = 12a_3 + 1$, $p_4 = 12a_4 + 1$, $p_5 = 4a_5 + 1$, and $p_i \nmid (p_j - 1)$ for $i \neq j$, it is rigorously true that there exists an odd integer $n$ (in fact infinitely many, independent of the CRT residue choices) with exactly

$$
\mathrm{gnu}(n) = 9410 + 323a_1 + 76a_2 + 38a_3 + 136a_4 + 68a_5
$$


isomorphism classes of groups. Sylow normality and Hall splitting exhaust all groups of order $n$ with no nonsplit exceptions, the Lazard correspondence gives a self-contained proof of the local single-actor menu matching Eick–Moede / `SOTGrps`, and the simultaneous Frobenius + diagonal $\mathrm{Aut}(C_A)$ orbit count is exact across all $165$ admissible support triples.

## The fact that differed most from what you expected

Going into the audit, the most natural place to expect a fatal gap or extra orbits was the multi-actor-on-one-kernel plus shared-actor regime—specifically triples such as $S_1 = \{p_1, p_4, p_5\}$ paired with $S_3 = \{u, p_4\}$, where the Frobenius generator $F_1$ acts *simultaneously* on three characters $(x_1, x_4, x_5)$ inside $\mathbb{F}_{R_1^4}^\times$. Naively, one expects that locking $F_1$ across multiple primes on the same irreducible kernel either creates extra relative-phase invariants between the actors on $P_1$, or restricts the Frobenius freedom available to reduce the shared prime $p_4$. In reality, because every admissible support triple has at most one shared prime, every other prime on $P_1$ is *private* and carries an unconstrained $\mathrm{Aut}(C_q) = \mathbb{F}_q^\times$ factor that completely absorbs $F_1$ on the private coordinates and leaves $F_1$ free on the shared prime. Equally striking is how $p_1$ (degree $2$) collapses from $a_1 + 6$ local classes when acting alone to *a single* class when paired with $p_4$ or $p_5$: irreducibility of $C_{p_4}$ shrinks the centralizer in $\mathrm{GL}_4(\mathbb{F}_{R_1})$ to the cyclic Singer group $\mathbb{F}_{R_1^4}^\times$, which contains a unique subgroup of order $p_1$.

## A fact outside the request that makes you suspect the structure

The linearity of the resulting formula $\mathrm{gnu}(n)$ (zero quadratic cross-terms like $a_2 a_3$ or $a_4 a_5$) sits on a razor-thin combinatorial knife-edge in the degree table. On $P_2$ and $P_3$, the two primes shared with $P_1$ are deliberately assigned *incompatible* degrees ($3$ vs. $4$), which prevents $\{p_2, p_3\}$ from coexisting on $P_2$ and $\{p_4, p_5\}$ from coexisting on $P_3$. If even one shared pair were given compatible degrees on *both* kernels (for instance, degree $3$ for both $p_2$ and $p_3$ on both $P_1$ and $P_2$), then $\{p_2, p_3\}$ would be simultaneously shared across two kernels, the private-coordinate cancellation would break down, and the simultaneous Frobenius action would produce a quadratic cross-term proportional to $(p_2 - 1)(p_3 - 1)/9 \sim a_2 a_3$. In addition, the hypothesis $p_i > 19$ is stronger than anything required by the algebraic group-count proof itself ($p_i \ge 7$ already suffices for $\gcd(3, p_i) = 1$ and the existence of residues of order $> 4$ in $\mathbb{F}_{p_i}^\times$), indicating that the $> 19$ threshold is inherited from external analytic or small-prime-classification guards rather than from an obstruction in the semidirect-product enumeration.