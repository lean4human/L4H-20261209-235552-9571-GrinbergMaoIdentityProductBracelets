# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting identity-product bracelets over finite groups (Grinberg–Mao, §11)

## Original statement

    Let $G$ be a finite group and let $n\ge 1$ be an integer. Write
    $$X_n(G)=\{(a_1,\ldots,a_n)\in G^n:a_1a_2\cdots a_n=1\}.$$
    Let the dihedral group $D_n$ of order $2n$ act on $X_n(G)$, with rotation $(a_1,\ldots,a_n)\mapsto(a_n,a_1,\ldots,a_{n-1})$ and reflection $(a_1,\ldots,a_n)\mapsto(a_n^{-1},\ldots,a_1^{-1})$. Let $B_n(G)=|X_n(G)/D_n|$ be its orbit count, $q=|G|$, and $t_d=|\{a\in G:a^d=1\}|$. Determine the orbit count by proving
    $$2nB_n(G)=\sum_{d\mid n}\varphi(d)t_dq^{n/d-1}+R_n,$$
    where $\varphi$ is Euler's totient function and
    $$R_n=\begin{cases}nq^m,&n=2m+1,\quad m\ge 0,\\m(q^m+t_2q^{m-1}),&n=2m,\quad m\ge 1.\end{cases}$$
    Thus division of the right-hand side by $2n$ gives the number of orbits.

## Source or original work

    Darij Grinberg and Peter Mao, Necklaces over a Group with Identity Product, arXiv:2405.08937v4 (4 August 2026), DOI 10.48550/arXiv.2405.08937. §11, first paragraph, printed p. 32: “Here, again, we can ask for the number of orbits”; §2, Definitions 2.1–2.4, printed pp. 3–4.

## Definitions and assumptions

    The product is taken in the given order in an arbitrary finite group $G$. The length $n$ is any positive integer. The sum ranges over all positive divisors $d$ of $n$. The specified rotation and reverse-and-invert reflection generate the action of $D_n$.
