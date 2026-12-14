# Two physical multipliers on a moving plane

We work over $\mathbb C$ with [the 38 active labels](forty.md) of an original eligible pencil. Use [the radial notation](radial.md) in a full orientation, so the column spaces of $A,N$ together span all of $O^*$. For general $y$, put

$$
Z=\langle Ay,Ny\rangle,\qquad X_Z=\{M\in L:M^t Z=0\},\qquad
 \mathcal C_Z=\{k\in\mathbb C^{38}:D_M k\in w(Z\otimes R^*)\ \ (M\in X_Z)\}.
$$

Then

$$
\dim X_Z=6,\qquad \dim\mathcal C_Z\le1,\qquad
       M\mapsto D_M k\text{ is injective on }X_Z\quad(0\ne k\in\mathcal C_Z).
 \tag{1}
$$

No assumption on the dimension $f$ is needed.

## 1. Injectivity

We use the facts about $Z$ in [Radial evaluations §4](radial.md). The plane is contained in no fixed proper space at general $y$, contains no fixed line, and cannot contain the entire image of any nonzero member of the pencil. The last statement uses finiteness of the rank-two members. Thus restriction to first matrices killing $Z$ by transpose does not lose either pencil equation, proving the first dimension. Also the family of $Z$'s has dimension at least two. Indeed choose $A$ of rank at least three. Modulo general $Z$ it has rank two, including at rank three because its image cannot contain general $Z$. Therefore the fiber, given in part by $Ay\in Z$, has projective dimension at most one.

For $0\ne k\in\mathcal C_Z$, write $I=\operatorname{supp}k$, $N_I=\{M\in L:a(M)|_I=0\}$. Let $D$ be the span of all columns of tests supported on $I$. Then $M^t D=0$ on $N_I$ by the product identity. We have $D\cap Z\ne0$ by evaluating at an ordinary radial matrix $xy^t$, where the first diagonal is invertible. Failure of injectivity would give $D+Z$ proper. By the preceding properties of a general $Z$ and the finite list of possible $D$'s, necessarily $\dim D=2$ and $D\cap Z$ is a line $z$. In using a fixed support on general flags here and below, one can choose a dense constructible stratum by linear equations, support conditions and minors. The same finite choice works even when several words exist at a flag.

Set $t=\dim(N_I\cap X_Z)$. The image of $M\mapsto D_M k$ has dimension $6-t$ on $X_Z$ and is on the single column $z$, so $t\ge2$. Also the matrices in this kernel have image in $(D+Z)^\perp$, on which at least one pencil constraint survives by full support. Thus $t\le3$. The lines $z$ and $(D+Z)^\perp$ both vary. Two general flags show that

$$
\dim N_I\ge2t,\qquad
       \dim\{C\in D\otimes R^*:w(C)|_{I^c}=0\}\ge 2(6-t).
$$

At $t=2$ the active outputs outside $I$ lie on a column plane, hence number at most eight, yet must handle a first space of dimension at least four. At $t=3$ they lie at most two directions above a column plane, so number at most sixteen, yet must handle six first dimensions at a cost of at least twenty. The bounds are those of [the rectangular appendix](../rectangles/rectangle-bounds.md). This proves injectivity.

## 2. An elementary restriction on squares

Let $X$ have dimension six and $H_0,H_1:X\to \mathbb C^8$ be such that every nonzero linear combination is injective. Consider any set of forms $\lambda_i\in X^*$ admitting linear functionals $\eta_i$ on the target with

$$
\eta_i H_0=s_i\lambda_i,\qquad
             \eta_i H_1=t_i\lambda_i,\qquad (s_i,t_i)\ne(0,0).
$$

Then the span of the squares $\lambda_i^2$ cannot contain all products $ab$ for $a\in A_0,\ b\in B_0$ with $\dim A_0,\dim B_0\ge3$.

To prove this put $W_0=H_0^{-1}(\operatorname{im}H_1)$ of dimension $q\ge4$, with inclusion $I:W_0\to X$ and $J:W_0\to X$ given by $H_1 J=H_0 I$. Every nontrivial combination of $I,J$ is injective. In particular $JW_0\not\subset IW_0$, since an endomorphism of a nonzero complex space has an eigenvector. Thus

$$
d=6-\dim(IW_0+JW_0)\le5-q .
$$

For $b\in X^*$ write $b_0=b I,\ b_1=b J$. The map $b\mapsto(b_0,b_1)$ has kernel dimension $d\le1$, and $(\lambda_i)_0\wedge(\lambda_i)_1=0$ by the two displayed equations. Polarization shows that every proposed product $ab$ satisfies

$$
a_0\wedge b_1-a_1\wedge b_0=0 .
\tag{2}
$$


There exists $b\in B_0$ with $b_0,b_1$ independent. Otherwise all these pairs have matrix rank at most one. By the two-by-two minors of sums they either have a common coefficient relation or lie on one common line in $W_0^*$. In the first case $B_0$ annihilates a $q$-space and has dimension at most two. In the second case the same conclusion holds for $d=0$. If $d=1$, then $q=4$ and both coordinate copies of the common line must occur in the pair space. Its generator must vanish on both inverse images in $W_0$ of $IW_0\cap JW_0$, under $I$ and $J$ respectively. These are two three-spaces. They are distinct, since if equal their two images would coincide, producing an eigenvector. Their sum is $W_0$, a contradiction.

Fix this $b$. Equation (2) forces

$$
a_0=\alpha b_0+\beta b_1,\qquad
                    a_1=\gamma b_0-\alpha b_1 .
$$

The triples $(\alpha,\beta,\gamma)$ arising from $A_0$ span at least $3-d$ dimensions. Let $U=\{w\in W_0:Jw\in IW_0\}$, $\dim U=2q-6+d$, and define $P:U\to W_0$ by $I P=J$ there. Comparing $a_0(Pw)=a_1(w)$ yields

$$
2\alpha b_1(w)+\beta b_1(Pw)-\gamma b_0(w)=0.
$$

The three forms of $w$ in this equation have rank at most $d$, hence common kernel of dimension at least $2q-6$. The kernel and its image by $P$ are both inside $\ker b_0\cap\ker b_1$, using $b_0(Pw)=b_1(w)$. This intersection has dimension $q-2\le2q-6$. Equality would make it a nonzero space preserved by $P$, again impossible by the eigenvector test. This proves the restriction on squares.

## 3. Varying the plane

Suppose the word space $\mathcal C_Z$ has dimension at least two generally. Choose two independent local sections $k_0,k_1$ at a smooth general point of the family of planes. The kernels of matrices of locally constant rank admit such sections by a nonzero minor. Shrink the open set so that the union of their supports $I$ is constant. Let $X=X_Z$ and define $H_j:X\to Z\otimes R^*$ by

$$
w(H_j(M))=D_M k_j .
$$

Every nonzero combination is injective by §1. For $i\in I$, take $\lambda_i=a_i|_X$, $\eta_i=w_i|_{Z\otimes R^*}$ and $(s_i,t_i)=((k_0)_i,(k_1)_i)$. Section 2 applies.

The family has dimension at least two, so its tangent space in $\operatorname{Hom}(Z,O^*/Z)$ contains a nonzero rank-one map $p\otimes h$, by the binary determinant over $\mathbb C$. Extend $M$ in the moving six-space. Then $\dot M^t|_Z=-(\bar M^t p)h$, where $\bar M^t:O^*/Z\to K^*$ is the induced map. Differentiate the identity $V^t D_M^2 k_j=M^t H_j(M)=0$. By the product formula for $\dot M\in L$,

$$
V^t D_M^2\dot k_j=2(\bar M^t p)\otimes hH_j(M).
$$

The left side uses only squares $\lambda_i^2$ with $i\in I$. The entries of $\bar M^t p$ span at least three forms on $X$. Otherwise the two independent pencil equations on the eight-space killing $Z$ would both be functions of that evaluation alone. The pencil would then have all columns in the inverse image of $\langle p\rangle$, a hyperplane. The entries of $hH_0(M),hH_1(M)$ together also span at least three forms. Otherwise on a four-dimensional common kernel both maps land in $(\ker h)\otimes R^*$ of dimension four. An everywhere-injective square pencil there is impossible by its homogeneous determinant. We have obtained the forbidden products of §2, proving (1).
