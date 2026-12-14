# Independent rows

We continue the [main proof](profile.md) with $h,h'$ independent modulo $H_0$ in (6). All rank and support bounds below are from the [rectangular appendix](rectangle-bounds.md).

## 1. Five tests determine a projective plane

For a group of value $\lambda$, a supported test satisfies $C(h'-\lambda h)=0$. Its rows are therefore on one line of $J$. Different groups give distinct lines. By §5.1 of the main proof, each group has at most one independent test. These spaces are fixed on the general open set. Since $d\ge5$, their row lines already fix $J$ over that set. Write the supported tests as

$$
u_i\otimes v_i,\qquad 1\le i\le d .
$$

Here $i$ indexes groups. We use $s$ for an individual label when needed. The space

$$
\mathscr K=\{\gamma:J\to O:u_i^t\gamma v_i=0,\ 1\le i\le d\}
$$

has dimension $8-d$, by independence of the tests. The center $\gamma=p h^t-x(h')^t$ lies in this space, has rank two and has image $P$. The planes $P$ form a family of dimension at least two by §2 of the main proof. It follows that $d=5$ and the centers are dense in the projective plane $\mathbb P\mathscr K$.

The vectors $u_i$ span $O^*$. Otherwise, for some fixed $x_0\ne0$ the space $\mathscr K$ would contain $x_0\otimes J^*$. The images of all of $\mathscr K$ together would then have dimension at most three, putting a fixed line in general $Z$. This is impossible by §2.

## 2. The unique dependence involves exactly three vectors

Reorder the tests so that $u_1,\ldots,u_4$ are a basis and
$u_5=\sum_{i=1}^{s}c_i u_i$, with all displayed $c_i\ne0$. Two $u_i$ cannot be proportional, since their distinct $v_i$ would force every $\gamma$ to map into one fixed hyperplane. Thus $s=2,3,4$. Choose coordinates in $J$ with $v_i=(1,-t_i)$ up to scale, for five distinct nonzero finite $t_i$. Write $\gamma=[p,x]$, and use the coordinates on $O$ given by the basis of $u_i$. Then

$$
p_i=t_i x_i\quad(1\le i\le4),\qquad
                \sum_{i=1}^{s} c_i(t_i-t_5)x_i=0.                \tag{10}
$$

This reselects the basis of $P$. On each of the five groups the two first evaluations remain nonzero. Indeed their restrictions to $P$ are proportional to $u_i^t|_P$ by the common spectral ratio and (3) of the main proof. A nonzero $u_i$ is not in general $Z$. Equation (10) shows directly that its ratio becomes $t_i$. We need no condition on the other groups in this basis.

One may take rational representatives $\gamma(y)$ at general $y$. For clarity, all relevant kernels, projections and bases are given by linear algebra over the function field. The line of the center comes from $E/(H_0\oplus H_0)$, so changing its representative rescales the result. Alternatively one can take the original general radial basis as a rational function of $y$ by choosing general constant coefficients in a rational frame. The argument by image dimension applies to this choice as well.

Suppose $s\ge3$. Choose primitive homogeneous polynomial coordinates $x_i(y)$ of degree $a\ge1$. The Plücker coordinates of $P$ are the forms $(t_j-t_i)x_i x_j$. After removing their greatest common divisor they have degree at most two, since the complementary coordinates come from $Ay\wedge Ny$. This degree comparison follows by unique factorization for proportional homogeneous polynomial lists. Any irreducible factor dividing all pairwise products must divide every $x_i$ except one. By (10) that exception must be outside the first $s$. For $s=4$ there is thus no common factor. For $s=3$ the common divisor with multiplicities divides $x_1,x_2,x_3$, so has degree at most $a-1$ since these three are not all proportional. Either way $a=1$.

For any pencil member $A_0$, polarize $x^t A_0 y=p^t A_0 y=0$ using a second argument in the kernel of the linear map $y\mapsto x$. This kernel also gives $p=0$. Since all $x,p$ span $O$, $A_0$ vanishes on the kernel. Write $A_0 y=l(x)$ with $l$ linear. We have

$$
\sum x_i l_i=\sum t_i x_i l_i=0 .
$$

Restrict to $x_j=0$ for $j>s$ and eliminate $x_s=\sum_{i<s} b_i x_i$, where all $b_i\ne0$. Subtraction gives $\sum_{i<s}(t_i-t_s)x_i l_i=0$. Each $l_i$, $i<s$, has zero coefficient of $x_i$ there. The square coefficients in the first displayed equation now force $l_s=0$. Comparing the mixed coefficients in both equations and using the distinct $t_i$ gives $l_i=0$ there for every $i\le s$.

For $s=4$ all $A_0$ would be zero. For $s=3$ the first three components of $l$ depend only on $x_4$, so every $A_0$ has rank at most two. This contradicts the pencil assumptions. We are left with $s=2$.

## 3. Three selected groups and at most two extra directions

Let $D=\langle u_1,u_2\rangle$. Select groups $1,2,5$, taking in each just the labels actually participating in its supported test. Write $I$ for their union and $m=|I|$.

By (10), $x_2$ is a fixed nonzero multiple of $x_1$, and the independent parameters are $x_1,x_3,x_4$. The vectors $p-t_3x$ and $p-t_4x$ range in complementary planes $F_3,F_4\subset O$, each spanning its respective plane. One plane is generated by the fourth coordinate and a line in the first two, and the other by the third coordinate and a different line in the first two. The lines are different by $t_1\ne t_2,\ t_3\ne t_4$.

Put $D_j=F_j^\perp$. Since $p-t_j x\in P\cap F_j$ is nonzero, $Z$ meets $D_j$ for every general flag. Project the anchor maps modulo $D_j$. Their projected images together span the quotient, yet their values are pointwise dependent. Reselect the basis of $S$ as $A^{(3)},A^{(4)}$ with respective images $D_3,D_4$, using the absence of a rank-one combination.

In each $D_j$ take a basis $e_j,f_j$ with first vector on $D_j\cap D$. Thus $D=\langle e_3,e_4\rangle$. Write

$$
A^{(j)} y=r_j(y)e_j+l_j(y)f_j .
$$

The two linear forms $r_j,l_j$ are independent. Every selected $u_i=\alpha e_3+\beta e_4$ has $\alpha\beta\ne0$ since it evaluates nontrivially on both $p-t_3x,p-t_4x$.

For a label in the selected group $i$, denote its original first coefficient by $A_*$. Since its value on $P$ has the ratio $t_i$,

$$
A_* y\in\langle A^{(3)}y,A^{(4)}y,u_i\rangle.
$$

Writing its components in $D_j$ as $R_j e_j+L_j f_j$ gives

$$
\frac{l_3R_3-r_3L_3}{\alpha l_3}
               =\frac{l_4R_4-r_4L_4}{\beta l_4}.                 \tag{11}
$$

If $l_3,l_4$ are relatively prime, then $l_j\mid L_j$ by (11), so $A_*\in S+D\otimes K$.

If they are proportional, scale to $l_3=l_4=l$. Now $r_3,r_4$ are independent modulo $l$. Otherwise the pencil has total row support of dimension at most two. Reducing the cleared equality (11) modulo $l$ gives

$$
(L_3,L_4)\equiv c(\alpha r_4,\beta r_3)\pmod l
$$

for a constant $c$. Thus each group adds at most one direction modulo $S+D\otimes K$, and together the selected groups add at most two.

Denote the number of independent extra directions by $q$, with $0\le q\le2$. Define

$$
L_0=\{M\in L:a(M)|_I=0\}.
$$

On $L_0$, $M^t$ kills $D$, since each selected test uses only its selected labels and $Bv_i$ is arbitrary. Conversely, after imposing $M^t D=0$ on $L$ only the $q$ extra conditions remain. As $S\cap(D\otimes K)=0$, $\dim L_0=6-q$. For $q\ge1$ the shared linear form $l$ exists and $Ml=0$, viewing linear forms on $K^*$ as vectors in $K$. For $q=2$, write rows as $f_3^tM,f_4^t M$ and take $r_3,r_4$, one additional vector, and $l$ as the column arguments. Then

$$
L_0=\left\{\begin{pmatrix}
                            *&0&*&0\\0&*&*&0
                          \end{pmatrix}\right\}.                 \tag{12}
$$


## 4. Two counts on the selected labels

For each selected group let $\ell_i$ be the rank of its second forms on $Bv_i=0$. Its first forms on $L$ span at least the four independent directions $u_i\otimes K\bmod S$. Weighting the second readings on $Bv_i=0$ by the nonzero test coefficients supplies $\ell_i$ independent relations among these first forms. Summing, and including the $q$ extra directions, gives

$$
m\ge12+q+\ell,\qquad
                     \ell=\ell_1+\ell_2+\ell_5\ge2.             \tag{13}
$$

If $\ell\le1$, at least twelve original second forms would have projected rank at most one modulo $K^*\otimes J$, violating the ten-label cap.

Let $s$ now denote the dimension of the tests in $D\otimes R^*$ supported on $I$, so $3\le s\le8$. Then

$$
\begin{aligned}
               m &\ge q+c_s,\qquad
                      (c_3,c_4,c_5,c_6,c_7,c_8)=(12,16,18,20,21,22),\\
           38-m &\ge b_q+8-s,\qquad (b_0,b_1,b_2)=(20,18,16).
 \end{aligned}                                                   \tag{14}
$$

For the first line, the restriction $M^t|_D$ on $L$ is arbitrary. Use the freedom with $M^t D=0$ to eliminate $q$ first forms in $I$, leaving the second coefficients unchanged. The rectangular bounds apply to the product tested on this $s$-space.

For $s=4$ the displayed 16 requires a detail. If the tests all have rows in $J$, this is the full $2\times2$ space times four columns up to transposition, requiring fourteen terms. If at most fifteen remain, the original second coefficients among them project to rank at most one modulo $K^*\otimes J$. In fact the scalar products of first forms and test forms span at least fourteen dimensions, and the projection supplies relations. This contradicts the ten-label cap. If the fourth test adds a row direction outside $J$, the projection of the second coefficients has rank at least four, since $M^t|_D$ is arbitrary and the fourth test is nonzero modulo $J$. Those four directions give relations on the first three tests, which already cost at least twelve terms. This proves 16 in both cases.

If we include any $j$ additional active labels and obtain a supported test space of dimension $s'$ in $D\otimes R^*$, the same argument gives

$$
m+j\ge q+c_{s'}.                         \tag{15}
$$

The original $q$ eliminations are still available.

For the second line of (14), restrict $M$ to $L_0$, leaving only $I^c$ among the active terms. The tests in $D\otimes R^*$ can be added freely to any test and eliminate $8-s$ labels. The costs for $q=0,1$ are direct. In (12), the second input's first row permits four substitutions, since the first column of (12) can be nonzero. Set that column to zero and compute on the other three dimensions at cost at least twelve. This gives $b_2=16$.

Comparing (13) and (14) leaves exactly

$$
(q,s,m)=(1,3,15),(2,4,18),(2,3,17),(2,3,16).
                                                                    \tag{16}
$$


## 5. Removing a further one or two terms

All four cases have $q>0$, so $Ml=0$ for $M\in L_0$. Besides the $8-s$ test eliminations, we can independently use $V(l\otimes R)$ to eliminate second forms if the pivot sets are disjoint. Let $D_C,D_B$ be the matrices of these two allowed adjustments, with rows indexed by $I^c$ among the active labels. The rank of $D_C$ is $8-s$. At least $38-m-18$ rows of $D_B$ are nonzero by the original hyperplane cap.

A row is required in every row basis of $D_C$ exactly when its coordinate vector belongs to the column space of $D_C$. If there are $j$ such rows, (15) implies $m+j\ge q+c_{s+j}$. In the first three cases in (16) this allows respectively zero, zero, and at most one such row. There are at least five, two, and three nonzero rows of $D_B$, respectively. Thus we can always eliminate one additional term without losing a test elimination, contradicting equality in the second line of (14).

For $(2,3,16)$, (13) gives $\ell=2$. The rank of $D_B$ is at least two. Otherwise a three-space of $B\in l\otimes R$ would have $V(B)$ supported in $I$. Its image $U$ under $V$ is fixed. Use the reselected basis in (10), giving a diagonal $T_I$ with the three fixed distinct nonzero values $t_1,t_2,t_5$ on these groups. If $V(B')=T_I V(B)$ on $I$ for two such matrices then $x y^t B'=p y^t B$ for every general $y$. Outside $I$ both readings are zero. Independence forces $B=B'=0$. Thus $U+T_I U$ has dimension six. Its projection to each group has dimension at most $1+\ell_i$, since $(l\otimes R)v_i$ is only one-dimensional. These dimensions sum to five, giving a contradiction.

Finally (15) with $j=1$ shows that $D_C$ has no required row in this last case. The coordinate vectors modulo its column space are all nonzero. If every two independent rows of $D_B$ gave proportional coordinate classes, all nonzero rows of $D_B$ would give the same projective class. Indeed one can compare each with at least one row of any independent pair. Take three such rows, available by the hyperplane cap. At least two independent combinations of their coordinate vectors would lie in the column space of $D_C$. Applying (15) with $j=3,s'\ge5$ would give $19\ge2+18$.

We can therefore choose two independent rows of $D_B$ with independent coordinate classes. Deleting those rows preserves the rank of $D_C$, allowing five test eliminations elsewhere. Only $38-16-2-5=15$ terms remain, contrary to the sixteen required for (12). This completes the independent case.
