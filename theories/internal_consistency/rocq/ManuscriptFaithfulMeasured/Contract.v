(** Lookup in the physical source model can be paired with a formation in
    the larger trace model. The eighth quantified field is its measured height. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTypedSourceTreeViews
 ArithmeticTypedVariable ArithmeticCallSyntax ArithmeticInductionSyntax ArithmeticSubstitutionComposition ArithmeticClauseRenaming.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptFormationGraph Require ProductRows.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Definition parameters (t:env) tags q R W P V K d C D E :env :=fun i=>nth i
 [q;R;t 0;t 1;tags;t 18;t 19;t 8;W;P;V;K;d;C;D;E]Zero.
Definition bound (a:env):=Add(a 0)(Add(Faithful.cap(a 2))(a 7)).
Definition input (a p:env):=And(row(a 0)(a 1)Lookup[a 13;p 0;p 1])
 (And(Faithful.formed(a 2)(a 3)(a 4)(a 12)(a 13)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6))
 (And(Depth.tree(a 5)(a 6)(p 3)(p 7))(Le(p 7)(a 7)))).
Definition output (a p:env):=Faithful.output(a 8)(a 9)(a 10)(a 11)(a 14)(a 15)(p 0)(p 4)(p 6).
Definition bad a p:=And(input a p)(Not(output a p)).
Definition test:=bad(fun i=>Var(8+i))Var.
Definition holds a:=Not(locals 8(bound a)test [] a).
Definition context t tags q R W P V K d C D E:=holds(parameters t tags q R W P V K d C D E).

Lemma at_fields a p:RoundLogic.call test(front 8 p)a=bad a p.
Proof.
 unfold RoundLogic.call,test,bad,input,output,Faithful.formed,Faithful.output,HeadFacts.lookup,Not.
 cbn [subst_formula];rewrite !fact_subst,TagPackets.formula_sub.
 unfold Depth.tree,Depth.row;rewrite fact_subst. cbn [map].
 rewrite ProductRows.tj_sub,ArithmeticTypedVariable.unary_subst;reflexivity.
Qed.
Lemma small a:bounded(holds a).
Proof. unfold holds,Not;apply bounded_imp;[apply locals_bounded|constructor].
 unfold test,bad,input,output,Not,Faithful.formed,Faithful.output,HeadFacts.lookup,Depth.tree,Depth.row,TagPackets.ready_formula,Storage.paid.
 repeat first[apply fact_bounded|apply bounded_and|apply bounded_imp|constructor].
Qed.
Lemma holds_ren a f:rename_formula f(holds a)=holds(act f a).
Proof. unfold holds,Not;cbn [rename_formula];rewrite locals_ren;unfold bound,Faithful.cap;cbn[rename_term];rewrite TagPackets.ceiling_ren;reflexivity. Qed.
Lemma context_ren t tags q R W P V K d C D E f:
 rename_formula f(context t tags q R W P V K d C D E)=
 context(act f t)(rn f tags)(rn f q)(rn f R)(rn f W)(rn f P)(rn f V)(rn f K)(rn f d)(rn f C)(rn f D)(rn f E).
Proof.
 unfold context;rewrite holds_ren;unfold holds,Not;f_equal;unfold locals.
Qed.
Theorem put G a
 (use:forall J f,mv G J f->forall p,derives J(input(act f a)p)->derives J(output(act f a)p)):
 derives G(holds a).
Proof.
 unfold holds;apply imp_intro. eapply(RoundLogic.eliminate _ 8 _ _ _ _ _ (here G _));intros J f m p fit no.
 rewrite app_nil_r,at_fields in no. eapply imp_elim;[exact(and_right _ _ _ no)|].
 exact(use J f (fun A h=>m A(under _ _ _ h))p(and_left _ _ _ no)).
Qed.
Definition wires idx X k cf x h g ht :env :=fun i=>nth i[idx;X;k;cf;x;h;g;ht]Zero.
Theorem read G t tags q R W P V K d C D E idx X x g
 (map0:derives G(context t tags q R W P V K d C D E))
 (lookup:derives G(row q R Lookup[C;idx;X]))
 (choice:FormationChoice.selected G t tags d C X x g):
 derives G(Faithful.output W P V K D E idx x g).
Proof.
 destruct choice as [cf k h ht formed measured price].
 pose(a:=parameters t tags q R W P V K d C D E).
 pose(p:=wires idx X k cf x h g ht).
 pose(low:=ArithmeticAdditionCancellation.extend_right G q(Add(Faithful.cap(t 0))(t 8))).
 pose(high:=ArithmeticDigitBounds.extend_left G q(Add(Faithful.cap(t 0))(t 8))).
 pose(mid:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G(Faithful.cap(t 0))(t 8))high).
 pose(tiny:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G(t 0)(Storage.ceiling(t 0)))mid).
 pose(large:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(t 0)(Storage.ceiling(t 0)))mid).
 pose(num:=and_left _ _ _(and_right _ _ _ formed)).
 pose(tag:=and_left _ _ _(and_right _ _ _(and_right _ _ _ formed))).
 assert(fit:forall i,i<8->le G(p i)(bound a)).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]] lim;try lia;first[
   exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 lookup)low)|
   exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 2 lookup)low)|
   exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 num)tiny)|
   exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0(and_left _ _ _ formed))tiny)|
   exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 tag)large)|
   exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 2 tag)large)|
   exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 num)tiny)|
   exact(transitive _ _ _ _ price(transitive _ _ _ _(ArithmeticDigitBounds.extend_left G(Faithful.cap(t 0))(t 8))high))]. }
 change(derives G(output a p));eapply or_elim;[apply classical|apply here|apply false_elim].
 eapply imp_elim;[exact(under _ _ _ map0)|].
 eapply(RoundLogic.introduce _ 8 _ _ _ _ p);[intros i k0;apply under,fit,k0|].
 rewrite app_nil_r,at_fields;apply and_intro;[apply under|apply here].
 exact(and_intro _ _ _ lookup(and_intro _ _ _ formed(and_intro _ _ _ measured price))).
Qed.
Print Assumptions small.
Print Assumptions put.
Print Assumptions read.
