# A seven-dimensional symmetric system

Use an eligible original pencil and the complex forty-term setup of [the simultaneous system](../core/universal-system.md). As there, $O,K,J$ have dimension four, $M:K\to O$ lies in $L=S^\perp$, the second inputs belong to $K\otimes J$, and $W D_M V(B)=MB$. There are 38 active labels. Write $Y=\ker y$ for a general hyperplane in $K$.

Suppose $\mathcal C\subset\operatorname{Sym}^2 K$ has dimension seven. Regard its elements as symmetric maps $K^*\to K$. Assume the following conditions.

* For general $Y$, the space $\mathcal C_Y=\{C\in\mathcal C:\operatorname{im}C\subset Y\}$ has dimension three and contains no nonzero rank-one element.
* There are linear maps $u:\mathcal C\to\mathbb C^{38}$, $R:L\to K^*\otimes J$ and $F:O\otimes K\to\mathbb C^{38}$ with

$$
D_Mu(C)=V(CR(M))+F(MC).                         \tag{1}
$$

* For general $Y$ and every rank-two $C\in\mathcal C_Y$, the physical inputs $CR(xy)$ for $x$ such that $xy\in L$ have joint column space $\operatorname{im}C$.

These conditions are impossible. We use [the local row lemma](../core/socle-rows.md), only its conclusion that the row module has dimension at most one at each local algebra. The [physical row inequality](../pencil/rows.md) supplies its table input. The argument below includes the length calculation, so it needs no assumption about reducedness of the base points. Global injectivity of $u$ is not required.

## 1. Two complementary supports

In each general $Y$, the determinant on the projective plane of $\mathcal C_Y$ vanishes at least along a curve. All its singular members have rank two. No two distinct projective members have the same support $D$, since their pencil in $\operatorname{Sym}^2 D$ would contain a rank-one element. Thus these planes $D\subset K$ vary in a family of dimension at least three. Indeed $Y$ has three parameters, there is at least one parameter at fixed $Y$, and each plane lies in a one-parameter family of hyperplanes.

Use an irreducible component giving such a family and take general supports. They can be chosen complementary in pairs. A pairwise incident family of planes in four dimensions has dimension at most two, since all its planes contain one line or are contained in one three-space. This follows by fixing two distinct intersecting planes. A third one outside their sum must contain their intersection, forcing the same for every incident plane inside the sum.

For any such general support $D$ with its $C$, write $L_D=\{M\in L:MD=0\}$. This has dimension six, since a loss of rank in restriction to $D$ would require a member of $S$ supported on $D$, and there are only finitely many such planes by the pencil assumptions. We claim

$$
\dim CR(L_D)=6.                            \tag{2}
$$

In fact the joint column space of all second inputs with evaluations supported in $\operatorname{supp}u(C)$ contains $D$, using (1) and the radial input hypothesis. There are only finitely many such joint spaces, and each proper space contains at most a two-parameter family of planes. Hence this joint space is $K$. If $M\in L_D$ and $CR(M)=0$, then $D_Mu(C)=0$. The active formula forces $M$ to kill the joint space, proving (2).

## 2. The finite base algebra

Let $Z\subset\mathbb P K$ be cut out by the three quadrics spanning $\mathcal C^\perp$. It has finite support, since a positive-dimensional component would meet a general $\mathbb P Y$ at a point $[k]$, giving $k^2\in\mathcal C_Y$. Pick a linear form $l$ nonvanishing at the support, and let $A$ be the algebra in the chart $l=1$. Write $v\in K\otimes A$ for the universal point, so $l(v)=1$. Let $F_d A$ be the filtration by polynomial degree.

We recall the elementary complete-intersection computation for this algebra. In the four-variable polynomial ring the three quadrics followed by $l$ have no nonzero common zero, hence are a regular sequence by the homogeneous system of parameters criterion for polynomial rings. Thus $l$ acts injectively on the quotient by the quadrics. Passing to $l=1$ identifies the degree $d$ part of that graded quotient with $F_d A$, by homogenization. Consequently the associated graded ring is the complete intersection of the three quadrics modulo $l$, now in three variables. Its Hilbert series is $(1+t)^3$ from the Koszul resolution. It has socle of dimension one in degree three. Indeed the top Tor with the residue field over the three-variable polynomial ring has dimension one in degree six by the resolution on the three quadrics, and equals the socle shifted by three using the Koszul resolution of the residue field on the variables. The graded pairing into degree three is therefore perfect. Every nonzero homogeneous principal ideal contains a nonzero socle element, by multiplying up to its last surviving degree.

In particular $\dim A=8$, $\dim F_1 A=4$ and $\dim F_2 A=7$. Choose $\epsilon:A\to\mathbb C$ annihilating $F_2 A$ and nonzero on $A/F_2 A$. The scalar pairing $\epsilon(ab)$ is nondegenerate by taking leading terms in the preceding graded pairing. Put $U=F_1 A$. Since $\epsilon(U^2)=0$ and $2\dim U=\dim A$, we have $U^\perp=U$. The four coordinates of $v$ span $U$, and

$$
\big\{\,\gamma(vv^t):\gamma\in A^*\,\big\}=\mathcal C. \tag{3}
$$

Indeed the annihilator consists of the quadrics vanishing in $A$, exactly the three defining quadrics by homogenization.

The algebra $A$ is a product of local complex Artin algebras, each Gorenstein. For clarity, the nondegenerate scalar pairing restricts nondegenerately to every factor. The orthogonal of its maximal ideal is precisely the socle by associativity, so this socle has dimension one.

## 3. Counting the row image

The map $M\mapsto Mv$ from $L\otimes A$ to $O\otimes A$ is split surjective. At the residue field of each local factor it is onto by the absence of rank-one elements in $S$, and an invertible minor lifts. Put

$$
H=\{v^tR(M):M\in L\otimes A,\ Mv=0\}\subset J\otimes A.
$$

By (1) evaluated on $C=vv^t$, the word $u(vv^t)$ satisfies

$$
D_Mu(vv^t)=V\big(v\otimes v^t R(M)\big)\qquad(Mv=0).
$$

Here $vv^t\in\mathcal C\otimes A$ by (3). On every local factor the coordinates of $v$ generate that algebra. The [local row lemma](../core/socle-rows.md) therefore gives $\dim_\mathbb C H\le8$, since there are at most eight factors. There is no need to assert that any coordinate of this word is a unit.

We finish by showing that $\dim_\mathbb C H\ge10$. Consider the space

$$
E_0=\{T:K\to J^*\text{ linear}:(Tv)\cdot H=0\text{ in }A\}.
$$

This condition is equivalent to $\epsilon((Tv)\cdot h)=0$ for all $h\in H$, since $H$ is an $A$-module and the pairing is nondegenerate. Thus $\dim E_0\ge16-\dim H$. For $T\in E_0$ there is a unique $d_T\in O^*\otimes A$ satisfying

$$
(Tv)\cdot(v^t R(M))=d_T(Mv)\qquad (M\in L\otimes A).
$$

Indeed the left side vanishes on the kernel of the split surjection above. The map $\delta(T)=\epsilon(d_T\otimes v)$ has image in $S$, since evaluation on any constant $M\in L$ gives $\epsilon$ applied to a quadratic in $v$. In particular $\dim\ker\delta\ge\dim E_0-2$.

For $T\in\ker\delta$, every coefficient of $d_T$ belongs to $U^\perp=U$, so $d_T=B_T v$ for some linear $B_T:K\to O^*$. Apply an arbitrary scalar functional on $A$ to the equation at constant $M$, and use (3). The result is

$$
\langle T,CR(M)\rangle
                    =\langle B_T,MC\rangle\qquad(C\in\mathcal C).
$$

On either of the two complementary supports from §1, take its rank-two $C$ and let $M$ run over $L_D$. Equation (2) shows that $T|_D$ lies in a space of dimension $8-6=2$. The two restrictions determine $T$, so $\dim\ker\delta\le4$ and $\dim E_0\le6$. This proves the lower bound ten, contradicting the local upper bound.
