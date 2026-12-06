(** Bounded induction over the actual six-rule certificate. Slot zero of
    the invariant is its physical code. Slots 1 through 6 hold the depth,
    the type and grade contexts, the subject, classifier and grade. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticArgumentPruning ArithmeticEquality ArithmeticFormulaActions ArithmeticFusedSymbolicVectorClock ArithmeticParallelPassObservation ArithmeticPrefixRules.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews TypingRows GradeInduction.
From ManuscriptProbeTelescope Require LocalRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation clock_value:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation rn:=rename_term.
Local Abbreviation op:=ArithmeticCheckerProgram.Rule.
Definition fields_of (x:nat->term):=[x 1;x 2;x 3;x 0;x 4;x 5;x 6].
Definition judgment p x:=fact (p 1)(Succ(p 0)) op (fields_of x).
Definition body A:=Imp(fact (Var 8)(Succ(Var 7)) op(fields_of Var)) A.
Definition property A p:=ArithmeticFusedSymbolicVectorClock.predicate 6 (p 0)(body A)p.
Definition earlier A p e:=ArithmeticInductionSyntax.before (property A p)e.
Lemma body_at A p x:clock_value 7(body A)p x=Imp(judgment p x)(clock_value 7 A p x).
Proof. unfold body,ArithmeticFusedSymbolicVectorClock.value;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma property_ren A p f:rename_formula(lift_rename f)(property A p)=property A(act f p).
Proof. unfold property,ArithmeticFusedSymbolicVectorClock.predicate;rewrite ArithmeticFusedSymbolicVectorClock.row_ren,
 ArithmeticFormulaActions.rename_shift;apply ArithmeticFusedSymbolicVectorClock.row_ext;intro j;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma earlier_ren A p e f:rename_formula f(earlier A p e)=earlier A(act f p)(rn f e).
Proof. unfold earlier;rewrite ArithmeticInductionSyntax.before_rename,property_ren;reflexivity. Qed.
Definition regs (xs:list term)i:=nth i [nth 3 xs Zero;nth 0 xs Zero;nth 1 xs Zero;nth 2 xs Zero;nth 4 xs Zero;nth 5 xs Zero;nth 6 xs Zero] Zero.
Lemma child_shape k a j ys (hit:nth_error(recursive_rows k a)j=Some(op,ys)):fields_of(regs ys)=ys.
Proof. destruct k;destruct j as [|[|[|[|[|j]]]]];cbn in hit;inversion hit;reflexivity. Qed.
Lemma decreases G k a j ys (hit:nth_error(recursive_rows k a)j=Some(op,ys)):
 derives G (Le (Succ(nth 3 ys Zero)) (nth 3(snd(head_row k a))Zero)).
Proof.
 destruct k;destruct j as [|[|[|[|[|j]]]]];cbn in hit;try discriminate;inversion hit;subst;
 cbn [snd head_row typing nth].
 all:match goal with |-derives _ (Le _ (node ?tag ?xs)) =>
  first [exact(GradeInduction.child_code G tag xs 5 ltac:(cbn;lia))|
         exact(GradeInduction.child_code G tag xs 6 ltac:(cbn;lia))|
         exact(GradeInduction.child_code G tag xs 7 ltac:(cbn;lia))|
         exact(GradeInduction.child_code G tag xs 2 ltac:(cbn;lia))] end.
Qed.
Definition use_row G A p x (T:derives G(judgment p x))
 (r:derives G(ArithmeticFusedSymbolicVectorClock.row 6(p 0)(body A)p(x 0))):derives G(clock_value 7 A p x).
Proof.
 pose proof(ArithmeticFusedSymbolicVectorClock.use G 6(p 0)(body A)p(x 0)x r (eq_reflexivity _ _) ltac:(
 intros [|[|[|[|[|[|[|j]]]]]]] hj;try lia;apply ArithmeticDiscreteOrder.reflects;
 first[exact(field_bound _ _ _ _ _ 0 T)|exact(field_bound _ _ _ _ _ 1 T)|exact(field_bound _ _ _ _ _ 2 T)|exact(field_bound _ _ _ _ _ 3 T)|exact(field_bound _ _ _ _ _ 4 T)|exact(field_bound _ _ _ _ _ 5 T)|exact(field_bound _ _ _ _ _ 6 T)])) as I.
 rewrite body_at in I;exact(imp_elim _ _ _ I T).
Qed.
Definition environment := nat->term.
Definition handles A C:=forall G (p a x:environment) k,In k TypingViews.types->
 derives G(TypingProgram.model (p 0)(p 2)(Succ(p 3))(p 1))->derives G(subst_formula p C)->derives G(judgment p x)->
 (forall j,j<TypingRows.arity k->derives G(Le(a j)(p 0)))->
 (forall j,derives G(Eq(nth j(snd(head_row k a))Zero)(nth j(fields_of x)Zero)))->
 TypingViews.premises G(p 1)(Succ(p 0))(recursive_rows k a)->TypingViews.premises G(p 2)(Succ(p 3))(original k a)->
 (forall j ys,nth_error(recursive_rows k a)j=Some(op,ys)->derives G(clock_value 7 A p(regs ys)))->
 derives G(clock_value 7 A p x).
Local Lemma advance A C (go:handles A C) G p e
 (M:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(env:derives G(subst_formula p C))
 (I:derives G(earlier A p e)):derives G(ArithmeticFusedSymbolicVectorClock.row 6 (p 0)(body A)p e).
Proof.
 apply ArithmeticFusedSymbolicVectorClock.intro;intros J f x mv fit code.
 rewrite body_at;apply imp_intro.
 pose proof(mv _ M) as M1;rewrite TypingViews.model_ren in M1.
 pose proof(mv _ env)as E1;rewrite ArithmeticFormulaActions.rename_subst_formula in E1.
 pose proof(mv _ I)as I1;rewrite earlier_ren in I1.
 eapply(LocalRows.inspect _ _ _ _ _ types op (fields_of x) _ type_group type_family (under _ _ _ M1) (here _ _)).
 intros k K L g a mg locals F child raw.
 rewrite ArithmeticFusedSymbolicVectorClock.value_ren.
 apply(go L (act g(act f p)) a (act g x) k K).
 - pose proof(mg _ (under _ _ _ M1)) as joined;rewrite TypingViews.model_ren in joined;exact joined.
 - pose proof(mg _ (under _ _ _ E1))as E2;rewrite ArithmeticFormulaActions.rename_subst_formula in E2;exact E2.
 - pose proof(mg _ (here _ (judgment (act f p) x))) as J0;unfold judgment in J0|-*;rewrite fact_rename in J0;exact J0.
 - exact locals.
 - intro j;pose proof(F j) as eqj;rewrite <-ArithmeticArgumentPruning.nth_rename in eqj;exact eqj.
 - exact child.
 - exact raw.
 - intros j ys hit. pose proof(mg _ (under _ _ _ I1))as I2;rewrite earlier_ren in I2.
   pose proof(mg _ (under _ _ _ code))as code2.
   pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I2
    (ArithmeticOrderDeductions.right_equality _ _ _ _ (ArithmeticEquality.transitivity _ _ _ _ (F 3) code2)
      (decreases _ _ _ _ _ hit)))as rec.
   unfold property in rec;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in rec.
   eapply use_row;[|exact rec];unfold judgment;rewrite(child_shape _ _ _ _ hit);exact(child j _ _ hit).
Qed.
Theorem over_typing A C (small:bounded A)(go:handles A C) G p x
 (M:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(env:derives G(subst_formula p C))
 (T:derives G(judgment p x)):derives G(clock_value 7 A p x).
Proof.
 assert(H:derives G(All(property A p))).
 { apply ArithmeticStrongInduction.course_of_values.
   - apply ArithmeticFusedSymbolicVectorClock.bounded_row,bounded_imp;[apply fact_bounded|exact small].
   - apply all_intro,imp_intro;apply(advance A C go _ (act S p) (Var 0)).
     + pose proof(renaming _ _ S M)as m;rewrite TypingViews.model_ren in m;apply under;exact m.
     + pose proof(renaming _ _ S env)as c;rewrite ArithmeticFormulaActions.rename_subst_formula in c;apply under;exact c.
     + unfold earlier,ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite <-property_ren;apply here. }
 pose proof(all_elim _ _ (x 0) H)as row;unfold property in row;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in row.
 exact(use_row G A p x T row).
Qed.
Print Assumptions over_typing.
