(** Nested finite enumeration under the actual R4 continuation binders. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRPositive.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFunctionalBounded DirectRFunctionalAddition.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeBoundedRealizer GroundDegreeSplit
 GroundDegreeBoundedBranches GroundDegreeBoundedList.
Import ListNotations Codes DirectRKernel.Core Structural NegativeLogic.
Unset Implicit Arguments.

Definition named x g:=object_at(name x)(name g).
Definition data_at {k}(G:Ctx nat k)env n x g c :=
 known G env(named x g) /\ Typed G(env c)(CaseAt n(env x)).
Lemma transport {k l}(G:Ctx nat k)(J:Ctx nat l)env eta n x g c f:
 Positive.extension G J f->rename f(env x)=eta x->rename f(env g)=eta g->
 rename f(env c)=eta c->data_at G env n x g c->data_at J eta n x g c.
Proof.
 intros ex eqx eqg eqc [[tx hx] case].
 change(Typed G(env x)(lift_closed Domain))in tx;change(Typed G(env g)(GAt(env x)))in hx.
 pose proof(Positive.extension_typed _ _ _ _ _ ex tx)as tx'.
 pose proof(Positive.extension_typed _ _ _ _ _ ex hx)as hx'.
 pose proof(Positive.extension_typed _ _ _ _ _ ex case)as case'.
 rewrite rename_lift_closed,eqx in tx';rewrite FunctionalBounded.rename_observed,eqx,eqg in hx';
 rewrite FunctionalBounded.rename_case,eqx,eqc in case';exact(conj(conj tx' hx')case').
Qed.
Lemma after {k} (env:nat->Term nat k) h j:j<>h->under h env j=shift(env j).
Proof. intro ne;unfold under;rewrite(proj2(Nat.eqb_neq _ _)ne);reflexivity. Qed.
Lemma child {k}(G:Ctx nat k)env n x g c h A:x<>h->g<>h->c<>h->data_at G env n x g c->
 data_at (G & A)(under h env)n x g c.
Proof. intros;apply(transport G (G & A)env(under h env)n x g c fsucc);[exact(Positive.extension_step A(Positive.extension_refl G))| | | |assumption];symmetry;now apply after. Qed.
Lemma transport_atom {k l}(env:nat->Term nat k)(eta:nat->Term nat l)f n x i:
 rename f(scoped env x)=scoped eta x->rename f(clause env n x i)=clause eta n x i.
Proof. intro eq;unfold clause;destruct(i<=?n);unfold EqAt,LeAt;rewrite !rename_application,!rename_lift_closed,eq;reflexivity. Qed.
Lemma appended {k}(G:Ctx nat k)env n z h A:
 h<32->shift(scoped env(term_of z))=scoped(under h env)(term_of z)->handlers G env n z->
 handlers(G & A)(under h env)n z.
Proof.
 intros lt eq hs i hi;rewrite after by lia.
 pose proof(weakening RankSorts _ _ A(hs i hi))as w;change
 (Typed(G & A)(shift(env(32+i)))(shift(Neg(clause env n(term_of z)i)))) in w.
 rewrite shift_neg in w;change(Typed(G & A)(shift(env(32+i)))(Neg(rename fsucc(clause env n(term_of z)i)))) in w. exact(eq_rect _ (fun T=>Typed(G & A)(shift(env(32+i)))(Neg T)) w _ (transport_atom env(under h env)fsucc n _ i eq)).
Qed.
Lemma argument {k}(G:Ctx nat k)(env:nat->Term nat k) n x i h:
 shift(scoped env x)=scoped(under h env)x->
 Typed (G & clause env n x i)(under h env h)(clause (under h env)n x i).
Proof.
 intro eq;pose proof(tV(G & clause env n x i) fzero)as v.
 change(Typed(G & clause env n x i)V0(shift(clause env n x i)))in v.
 unfold under at 1;rewrite Nat.eqb_refl;rewrite <-(transport_atom env(under h env)fsucc n x i eq);exact v.
Qed.
Lemma binary_move {k}(env:nat->Term nat k) b x gx y gy h:x<>h->y<>h->
 shift(scoped env(term_of(binary b(named x gx)(named y gy))))=
 scoped(under h env)(term_of(binary b(named x gx)(named y gy))).
Proof.
 intros nx ny;cbn [binary named term_of invoke spine fold_left scoped];rewrite !after by assumption.
 unfold shift;rewrite !rename_application,rename_lift_closed;reflexivity.
Qed.
Lemma binary_simple b x gx y gy:x<32->y<32->simple(term_of(binary b(named x gx)(named y gy))).
Proof. intros;repeat apply apply_simple;first [apply constant|now apply low]. Qed.
Definition two n b :=let x:=named 0 4 in let y:=named 1 8 in
 bind_choices 32(choices n(term_of(binary b x y)))
 (cases n(name 0)(name 5)(fun i ei=>cases n(name 1)(name 9)
  (fun j ej=>binary_branch n b x y i j ei ej)11)10).
Theorem two_typed {k}(G:Ctx nat k)env n b:
 data_at G env n 0 4 5->data_at G env n 1 8 9->
 Typed G(scoped env(two n b))(CaseAt n(scoped env(term_of(binary b(named 0 4)(named 1 8))))).
Proof.
 intros src dst;unfold two;apply introduction.
 - apply binary_simple;lia.
 - exact(proj1(binary_known G env b _ _ (proj1 src)(proj1 dst))).
 - intros l J eta f ext eq hs.
   pose proof(transport _ _ _ _ _ _ _ _ f ext (eq 0 ltac:(lia))(eq 4 ltac:(lia))(eq 5 ltac:(lia))src)as X.
   pose proof(transport _ _ _ _ _ _ _ _ f ext (eq 1 ltac:(lia))(eq 8 ltac:(lia))(eq 9 ltac:(lia))dst)as Y.
   apply application;[exact(proj1(proj1 X))|exact(proj2 X)|].
   intros i hi A;set(theta:=under 10 eta).
   pose proof(child J eta n 0 4 5 10 A ltac:(lia) ltac:(lia) ltac:(lia) X)as X1.
   pose proof(child J eta n 1 8 9 10 A ltac:(lia) ltac:(lia) ltac:(lia) Y)as Y1.
   pose proof(appended J eta n (binary b(named 0 4)(named 1 8)) 10 A ltac:(lia)
     (binary_move eta b 0 4 1 8 10 ltac:(lia)ltac:(lia))hs)as hs1.
   assert(vi:Typed(J & A)(theta 10)(clause theta n(name 0)i)).
   { apply argument;cbn [scoped];symmetry;apply after;lia. }
   apply application;[exact(proj1(proj1 Y1))|exact(proj2 Y1)|].
   intros j hj B;set(phi:=under 11 theta).
   pose proof(child _ theta n 0 4 5 11 B ltac:(lia) ltac:(lia) ltac:(lia) X1)as X2.
   pose proof(child _ theta n 1 8 9 11 B ltac:(lia) ltac:(lia) ltac:(lia) Y1)as Y2.
   apply(binary_typed ((J & A) & B) phi n b (named 0 4)(named 1 8)i j(name 10)(name 11)
       (proj1 X2)(proj1 Y2)).
   + apply(appended _ theta n _ 11 B ltac:(lia)(binary_move theta b 0 4 1 8 11 ltac:(lia) ltac:(lia))hs1).
   + change(Typed ((J & A) & B)(phi 10)(clause phi n(name 0)i)).
     unfold phi at 1;rewrite after by lia.
     pose proof(weakening RankSorts _ _ B vi)as moved;rewrite <-(transport_atom theta phi fsucc n(name 0)i);[exact moved|].
     symmetry;change(phi 0=shift(theta 0));apply after;lia.
   + exact(argument (J & A) theta n (name 1) j 11 (eq_sym(after theta 11 1 ltac:(lia)))).
Qed.
Print Assumptions two_typed.

Definition one n:=let x:=named 0 2 in let y:=unary x in
 bind_choices 32(choices n(term_of y))
 (cases n(name 0)(name 3)(fun i ei=>
 if i<=?n then output n y (S i)(invoke Law_succ_congr(fields x++fields(numerical i)++[ei]))
 else call(name(32+S n))(ord_trans(threshold n)x y ei(invoke Law_le_succ(fields x))))10).
Theorem one_typed {k}(G:Ctx nat k)env n:data_at G env n 0 2 3->
 Typed G(scoped env(one n))(CaseAt n(scoped env(term_of(unary(named 0 2))))).
Proof.
 intros src;unfold one;apply introduction.
 - apply apply_simple;[apply constant|apply low;lia].
 - exact(proj1(unary_known G env _ (proj1 src))).
 - intros l J eta f ext eq hs.
   pose proof(transport _ _ _ _ _ _ _ _ f ext (eq 0 ltac:(lia))(eq 2 ltac:(lia))(eq 3 ltac:(lia))src)as X.
   apply application;[exact(proj1(proj1 X))|exact(proj2 X)|].
   intros i hi A;set(theta:=under 10 eta).
   pose proof(child J eta n 0 2 3 10 A ltac:(lia) ltac:(lia) ltac:(lia) X)as X1.
   apply(step_typed (J & A) theta n (named 0 2)i(name 10)(proj1 X1)).
   + apply(appended J eta n _ 10 A ltac:(lia));[|exact hs].
     cbn [unary named term_of invoke spine fold_left scoped];rewrite after by lia.
     unfold shift;rewrite rename_application,rename_lift_closed;reflexivity.
   + exact(argument J eta n (name 0) i 10 (eq_sym(after eta 10 0 ltac:(lia)))).
Qed.
Definition initial_cases n:=bind_choices 32(choices n(num 0))(call(name 32)(refl(numerical 0))).
Theorem initial_typed {k}(G:Ctx nat k)env n:
 Typed G(scoped env(initial_cases n))(CaseAt n(lift_closed zero)).
Proof. apply(introduction G env n (num 0));[apply constant|apply lift_closed_typed,Foundations.zero_typed|].
 intros l J eta f ext eq hs.
 exact(arrow_application _ _ _ _ _ (hs 0 ltac:(lia)) (eq_refl_at J eta _ (num_known J eta 0))).
Qed.
Print Assumptions one_typed.
