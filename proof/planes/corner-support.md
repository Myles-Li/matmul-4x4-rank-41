# Minimum support of a two-by-two corner

Let a complex length-forty formula on four-dimensional spaces $I,J,K$ be

$$
\operatorname{tr}(XYZ)=\sum_{i=1}^{40}\alpha_i(X)\beta_i(Y)\gamma_i(Z),
 \qquad X:J\to I,\quad Y:K\to J,\quad Z:I\to K .
$$

A full two-by-two corner in one slot is the whole matrix space on a fixed pair of two-dimensional supports. The supports may be chosen in arbitrary bases. We prove the following bounds on the number of original labels whose coefficient in that slot is nonzero on the space.

* At least 24 labels see a full two-by-two corner.
* At least 25 labels see a full three-by-two or two-by-three corner.

We use the [rectangular appendix](../rectangles/rectangle-bounds.md), §§1–3 and the full four-by-two bound there. In particular for a subspace of dimension $d$ in two-by-four or four-by-two, with four unrestricted columns in the multiplication, we have costs at least

$$
\begin{array}{c|rrrrrrrrr}
d&0&1&2&3&4&5&6&7&8\\ \hline
f(d)&0&4&8&12&14&18&20&24&26 .
\end{array}
$$


## 1. Four dimensions outside a full corner

For $d=4$, if the space is not a full two-by-two corner, its cost is at least sixteen. Transposition of the space exchanges the other two slots, so take the space in two-by-four. Right support of dimension four already requires sixteen independent second reads. Right support two forces a full corner. In the remaining case the actual format is two-by-three with both supports full.

For general $x$ in the two-dimensional space, choose $y(x)\ne0$ rationally so that $x y(x)^t$ belongs to the four-space. There are just two linear equations on the three entries of $y(x)$. At a general member of this family the active set of a fixed formula is constant and yields an operator of rank four on the second input. The active outputs must span eight dimensions, since the values include $x\otimes\mathbb C^4$ at general $x$. Writing $u$ for the active second rank, the active and inactive counts are at least $8+u-4$ and $12-u$, respectively. This proves the bound sixteen.

## 2. Two simultaneous eliminations

Choose splittings $I=I_0\oplus I_1,\ J=P\oplus Q$ into planes, and use the corner $L=\operatorname{Hom}(P,I_1)$, extended by zero on $Q$. Put

$$
S=\{i:\alpha_i|_L\ne0\},\quad T=S^c,\quad n=|S|,\quad m=40-n .
$$

Extend by zero in the same way in the following definitions:

$$
\begin{split}
 X_P&=\operatorname{Hom}(P,I),\quad X^1=\operatorname{Hom}(J,I_1),\\
 Y_Q&=\operatorname{Hom}(K,Q),\quad Z_0=\operatorname{Hom}(I_0,K),\\
 p&=\operatorname{rank}\alpha_T|_{X_P},\quad p'=\operatorname{rank}\alpha_T|_{X^1},\\
 q&=\operatorname{rank}\beta_S|_{Y_Q},\quad q'=\operatorname{rank}\gamma_S|_{Z_0}.
\end{split}
$$


Both $p,p'\le4$, since the corresponding kernels contain $L$. We have

$$
n\ge14+q+q',\qquad
            n\ge f(8-p)+q,\qquad m\ge f(8-q)+p .                  \tag{1}
$$

The last two also hold with primes. For the first bound, a general $X\in L$ detects every label of $S$. The images of the unused input spaces $Y_Q,Z_0$ on $S$ are orthogonal under this invertible diagonal, so admit disjoint pivot sets. Indeed a vector of one image supported on a pivot set for the other and orthogonal to it would have to vanish. Solve for corrections in those two spaces to annul the two sets of labels. The other terms must still compute the full corner, of cost fourteen. For the second bound restrict to the $(8-p)$-space in $X_P$ where $\alpha_T$ vanishes. Only $S$ contributes, and unused $Y_Q$ corrections annul $q$ terms. For the third restrict to the $(8-q)$-space in $Y_Q$ where $\beta_S$ vanishes, using only $T$ and annulling $p$ terms by corrections from $X_P$. The primed versions interchange the two sides.

Suppose one of $q,q'$, say $q$, is at most three. Then $p=4$, since $f(8-j)+j\ge21$ for $0\le j\le3$ and otherwise the last two inequalities in (1) would require at least 42 terms. Thus $n\le18$, so $q+q'\le4$. Apply the same argument using the smaller number, now at most two, and obtain $n\le16$. The smaller is now at most one, giving $n\le12$, impossible. We have proved $q,q'\ge4$, hence $n\ge22$ for every corner in every slot.

If $q=4$, the four-dimensional subspace of $Y_Q$ killed by $\beta_S$ is seen by at most $m\le18$ labels, hence is not a full corner. By §1 we have $m\ge16+p$, so $p\le2$, forcing $n\ge20+4=24$. Then $m\le16$ forces $p=0$, giving $n\ge26+4$ and thus $m<16$, a contradiction. The same applies to $q'=4$. Consequently

$$
q,q'\ge5,\qquad n\ge24 .
$$


A full three-by-two corner with support size 24 would have the same support as any two-by-two subcorner. Take the common two-dimensional inner support $P$. The corrections from $Y_Q$ annul at least five terms, leaving at most nineteen for a product of cost at least twenty. This is impossible. Transposition proves the remaining orientation.
