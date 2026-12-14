(** The transformed logical instructions store exactly the key whose price
    is proved. Transitivity computes one midpoint and uses it in both rows. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticSubstitutionFunctionality ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require Payment.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPricedLift Require Profile.
From ManuscriptSignedSubstitution Require Import Logical.
From ManuscriptConversionSigned Require Import Branch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(RoundLogic.mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation limit:=Profile.limit.
Local Abbreviation regs:=Logical.regs.

Local Lemma install G e i b r h
 (F:derives G(Frame.setup e))(reg:Workspace.small G b(Answer.price e))
 (kids:derives G(EquationRows.rows(e 11)(Succ(e 10))(EquationProgram.child i b)))
 (source:derives G(EquationRows.rows(e 9)(Succ(e 8))(EquationProgram.syntax i b)))
 (price:le G(Write.component i b 1)(limit r h)):
 derives G(Ticket.packet e(Write.tag i)(b 0)(Write.component i b 2)(Write.component i b 3)r h).
Proof.
 pose(row:=fst(EquationStorage.store G(e 10)(e 9)(Succ(e 8))(e 11)(Answer.price e)i b
 (Frame.get _ _ Frame.six F)reg(Frame.get _ _ Frame.signed_space F)kids source)).
 apply(Ticket.put _ _ _ _ _ _ _ _ (Write.component i b 1));[destruct i;exact row|exact price].
Qed.
Local Lemma child_fee G e z parent q r h j
 (fees:derives G(Request.fees e z parent r h))(pred:derives G(Eq h(Succ j)))(old:le G q(Q j)):
 derives G(Request.fees e z q(Succ r)j).
Proof.
 apply and_intro;[exact(transitive _ _ _ _ (and_left _ _ _ fees)(Double.bump 1 G r))|].
 exact(and_intro _ _ _ old(transitive _ _ _ _ (Cost.room G r h j pred)(and_right _ _ _(and_right _ _ _ fees)))).
Qed.
Record bank G e n r h:Type:=Bank {
 env_ok:derives G(Frame.setup e);depth:le G n(e 6);room:le G(limit r h)(Answer.price e)
}.
Local Arguments env_ok {_ _ _ _ _}. Local Arguments depth {_ _ _ _ _}. Local Arguments room {_ _ _ _ _}.
Local Lemma setup_at G e n k z d r h (F:derives G(Frame.setup e))(active:derives G(Operand.active e n k z))
 (fees:derives G(Request.fees e z d r h)):bank G e n r h.
Proof. exact(Bank _ _ _ _ _ F (Logical.depth_in _ _ _ _ _ F active)(and_right _ _ _(and_right _ _ _ fees))). Qed.
Local Lemma transport G J f e n r h(m:ArithmeticSourceModelWitnesses.extends G J f)(b:bank G e n r h):
 bank J(act f e)(rn f n)(rn f r)(rn f h).
Proof. destruct b as [F n0 cap];constructor.
 - pose proof(m _ F)as dst;rewrite Frame.setup_ren in dst;exact dst.
 - exact(m _ n0).
 - pose proof(m _ cap)as fee;cbn [rename_formula]in fee;unfold Answer.price in fee;
   rewrite Profile.limit_ren,ArithmeticTermTowerBounds.iterate_rename in fee;exact fee.
Qed.
Local Lemma wire G e k z s x (sub:derives G(Operand.cut e k z s x)):le G x(e 6).
Proof. exact(Payment.within _ _ _ _ _ 3 sub). Qed.
Local Lemma row_ren e b n c x y f:rename_formula f(Answer.written e b n c x y)=
 Answer.written(act f e)b(rn f n)(rn f c)(rn f x)(rn f y).
Proof. unfold Answer.written;rewrite fact_rename;reflexivity. Qed.

Theorem reflexive_case:Branch.branch EquationProgram.refl.
Proof.
 intros G e a n k z x y r h j D E A L R fees pred body.
 pose(F:=Branch.funded D);pose(b:=regs[n;x]).
 pose(eq:=ArithmeticSubstitutionFunctionality.substitution_unique G _ _ k z(a 1)x y(Frame.get _ _ Frame.cuts F)L R).
 eapply Ticket.endpoints;[apply eq_reflexivity|exact eq|].
 apply(install G e EquationProgram.refl b r h F).
 - intros [|[|i]];first[exact(Write.magnitude _ _ _ F(Logical.depth_in _ _ _ _ _ F A))|
    exact(Write.magnitude _ _ _ F(wire _ _ _ _ _ _ L))|apply zero|destruct i;apply zero].
 - apply eq_reflexivity.
 - pose(s:=and_left _ _ _(Branch.scopes _ _ _ F(Branch.top D))).
   exact(and_intro _ _ _ (Operand.after _ _ _ _ _ _ _ F A(Logical.depth_eq _ _ _ _ _ _ E s)L)(eq_reflexivity _ _)).
 - apply(Cost.wrap G ERefl r h j x pred).
   pose(v:=Cut.accepted G _ _ k z(a 1)x r j(Frame.get _ _ Frame.cuts F)L(and_left _ _ _ fees)body).
   exact(transitive _ _ _ _ v(transitive _ _ _ _ (Cost.cut G r j)(Cost.same G r j))).
Qed.

Local Definition first (b:bool)(x y:term):=if b then y else x.
Local Definition last (b:bool)(x y:term):=if b then x else y.
Local Lemma unary_write G e b n x y c r h j (space:bank G e n r h)(pred:derives G(Eq h(Succ j)))
 (xb:le G x(e 6))(yb:le G y(e 6))(paid:le G c(limit(Succ r)j))(row:derives G(Answer.written e b n c x y)):
 derives G(Ticket.packet e true n(first b x y)(last b x y)r h).
Proof.
 pose(v:=regs[n;c;x;y]);pose(F:=env_ok space).
 pose(csmall:=transitive _ _ _ _ paid(transitive _ _ _ _ (Cost.room _ _ _ _ pred)(room space))).
 assert(fit:Workspace.small G v(Answer.price e)).
 { intros [|[|[|[|i]]]];first[exact(Write.magnitude _ _ _ F(depth space))|exact csmall|
    exact(Write.magnitude _ _ _ F xb)|exact(Write.magnitude _ _ _ F yb)|apply zero|destruct i;apply zero]. }
 destruct b;[apply(install _ _ EquationProgram.sym v r h F fit)|apply(install _ _ EquationProgram.reduce v r h F fit)].
 all:first[exact(and_intro _ _ _ row(eq_reflexivity _ _))|apply eq_reflexivity|exact(Cost.wrap _ _ _ _ _ c pred paid)].
Qed.
Local Lemma unary G e b n x y r h j (space:bank G e n r h)(pred:derives G(Eq h(Succ j)))
 (xb:le G x(e 6))(yb:le G y(e 6))(child:derives G(Ticket.packet e b n x y(Succ r)j)):
 derives G(Ticket.packet e true n(first b x y)(last b x y)r h).
Proof.
 eapply(Ticket.read _ _ _ _ _ _ _ _ _ child);intros J f m c paid row;rewrite Ticket.ren.
 pose(here0:=unary_write J(act f e)b(rn f n)(rn f x)(rn f y)c(rn f r)(rn f h)(rn f j)
  (transport _ _ _ _ _ _ _ m space)(m _ pred)(m _ xb)(m _ yb)paid row).
 destruct b;exact here0.
Qed.
Theorem reduce_case:Branch.branch EquationProgram.reduce.
Proof.
 intros G e a n k z x y r h j D E A L R fees pred old.
 pose(b:=setup_at _ _ _ _ _ _ _ _ (Branch.funded D)A fees).
 apply(unary _ _ false _ x y _ _ j b pred(wire _ _ _ _ _ _ L)(wire _ _ _ _ _ _ R)).
 exact(Branch.recursive _ _ _ _ 0 _ _ _ _ _ _ _ _ D eq_refl E A L R(child_fee _ _ _ _ _ _ _ _ fees pred old)).
Qed.
Theorem sym_case:Branch.branch EquationProgram.sym.
Proof.
 intros G e a n k z x y r h j D E A L R fees pred old.
 pose(b:=setup_at _ _ _ _ _ _ _ _ (Branch.funded D)A fees).
 apply(unary _ _ true _ y x _ _ j b pred(wire _ _ _ _ _ _ R)(wire _ _ _ _ _ _ L)).
 exact(Branch.recursive _ _ _ _ 0 _ _ _ _ _ _ _ _ D eq_refl E A R L(child_fee _ _ _ _ _ _ _ _ fees pred old)).
Qed.

Local Lemma binary_write G e n x t y l v r h j (space:bank G e n r h)(pred:derives G(Eq h(Succ j)))
 (xb:le G x(e 6))(tb:le G t(e 6))(yb:le G y(e 6))
 (lp:le G l(limit(Succ r)j))(lr:derives G(Answer.written e true n l x t))
 (vp:le G v(limit(Succ r)j))(vr:derives G(Answer.written e true n v t y)):
 derives G(Ticket.packet e true n x y r h).
Proof.
 pose(a:=regs[n;l;v;x;t;y]);pose(F:=env_ok space).
 pose(bound:=transitive _ _ _ _ (Cost.room _ _ _ _ pred)(room space)).
 apply(install G e EquationProgram.trans a r h F).
 - intros [|[|[|[|[|[|i]]]]]];first[exact(Write.magnitude _ _ _ F(depth space))|
   exact(transitive _ _ _ _ lp bound)|exact(transitive _ _ _ _ vp bound)|
   exact(Write.magnitude _ _ _ F xb)|exact(Write.magnitude _ _ _ F tb)|exact(Write.magnitude _ _ _ F yb)|apply zero|destruct i;apply zero].
 - exact(and_intro _ _ _ lr(and_intro _ _ _ vr(eq_reflexivity _ _))).
 - apply eq_reflexivity.
 - exact(Cost.join G ETrans r h j l v pred lp vp).
Qed.
Local Lemma right_child G e n x t y l r h j (space:bank G e n r h)(pred:derives G(Eq h(Succ j)))
 (xb:le G x(e 6))(tb:le G t(e 6))(yb:le G y(e 6))
 (lp:le G l(limit(Succ r)j))(lr:derives G(Answer.written e true n l x t))
 (right:derives G(Ticket.packet e true n t y(Succ r)j)):derives G(Ticket.packet e true n x y r h).
Proof.
 eapply(Ticket.read _ _ _ _ _ _ _ _ _ right);intros J f m v vp vr;rewrite Ticket.ren.
 pose proof(m _ lr)as left_row;rewrite row_ren in left_row.
 pose proof(m _ lp)as left_price;cbn [rename_formula]in left_price;rewrite Profile.limit_ren in left_price.
 exact(binary_write J(act f e)(rn f n)(rn f x)(rn f t)(rn f y)(rn f l)v(rn f r)(rn f h)(rn f j)
  (transport _ _ _ _ _ _ _ m space)(m _ pred)(m _ xb)(m _ tb)(m _ yb)left_price left_row vp vr).
Qed.
Local Lemma trans_at G e a n k z x t y r h j (D:Branch.data G e EquationProgram.trans a)
 (E:derives G(Eq(a 0)(Succ n)))(A:derives G(Operand.active e n k z))
 (L:derives G(Operand.cut e k z(a 3)x))(M:derives G(Operand.cut e k z(a 4)t))(R:derives G(Operand.cut e k z(a 5)y))
 (fees:derives G(Request.fees e z(Write.component EquationProgram.trans a 1)r h))(pred:derives G(Eq h(Succ j)))
 (old:Cost.charges G EquationProgram.trans a j):derives G(Ticket.packet e true n x y r h).
Proof.
 pose(space:=setup_at _ _ _ _ _ _ _ _ (Branch.funded D)A fees).
 pose(l:=Branch.recursive _ _ _ _ 0 _ _ _ _ _ _ _ _ D eq_refl E A L M(child_fee _ _ _ _ _ _ _ _ fees pred(fst old))).
 pose(v:=Branch.recursive _ _ _ _ 1 _ _ _ _ _ _ _ _ D eq_refl E A M R(child_fee _ _ _ _ _ _ _ _ fees pred(snd old))).
 eapply(Ticket.read _ _ _ _ _ _ _ _ _ l);intros J f m c price row;rewrite Ticket.ren.
 pose proof(m _ v)as other;rewrite Ticket.ren in other.
 exact(right_child J(act f e)(rn f n)(rn f x)(rn f t)(rn f y)c(rn f r)(rn f h)(rn f j)
  (transport _ _ _ _ _ _ _ m space)(m _ pred)(m _ (wire _ _ _ _ _ _ L))(m _ (wire _ _ _ _ _ _ M))
  (m _ (wire _ _ _ _ _ _ R))price row other).
Qed.
Theorem trans_case:Branch.branch EquationProgram.trans.
Proof.
 intros G e a n k z x y r h j D E A L R fees pred old.
 pose(F:=Branch.funded D);pose(left:=and_left _ _ _(Branch.subproof D 0 _ eq_refl)).
 pose(mid:=and_right _ _ _(Branch.scopes _ _ _ F left)).
 eapply(Operand.compute G e n k z(a 4)_ F A(Logical.depth_eq _ _ _ _ _ _ E mid));intros J f m t sub.
 rewrite Ticket.ren.
 pose proof(m _ A)as active;rewrite Operand.active_ren in active.
 pose proof(m _ L)as lx;pose proof(m _ R)as ry;unfold Operand.cut in lx,ry;rewrite fact_rename in lx,ry.
 pose proof(m _ fees)as bill;rewrite Request.fees_ren,Replay.component_ren in bill.
 exact(trans_at J(act f e)(act f a)(rn f n)(rn f k)(rn f z)(rn f x)t(rn f y)(rn f r)(rn f h)(rn f j)
   (Branch.copied _ _ _ _ _ _ m D)(m _ E)active lx sub ry bill(m _ pred)(m _ (fst old),m _ (snd old))).
Qed.
Print Assumptions reflexive_case.
Print Assumptions reduce_case.
Print Assumptions sym_case.
Print Assumptions trans_case.
