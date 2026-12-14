(** A six-rule telescope of any length supplies an original Context row.
    Induct on its actual depth. Every annotation obtains its Scope from
    the erasure used by that particular ctx_cons. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticFactTransport ArithmeticCallSyntax
 ArithmeticArgumentPruning ArithmeticCallCongruence ArithmeticCallArguments ArithmeticSuccessorDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeTelescope Require DomainRow LocalRows TypedContext.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandWeakening Require Install.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Definition fires (a:env)n D E:=Imp(VariablePremises.wf(a 0)(a 1)n D E)(raw(a 4)(a 5)Context[n;D]).
Definition schema(_:bool):=fires(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma point b e c x:instance 2 schema b e c x=fires e c(x 0)(x 1).
Proof. unfold instance,schema,fires,VariablePremises.wf,ShiftFrame.raw;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;apply fact_bounded. Qed.
Lemma fee G a n D (F:derives G(funded a))(n0:derives G(Le n(a 0)))(d0:derives G(Le D(a 0))):
 derives G(Le(invoke Context[n;D])(a 4)).
Proof.
 pose(v:=fun i=>nth i[n;D]Zero).
 pose proof(Workspace.pay G(invoke Context[Var 0;Var 1])v(a 0)ltac:(vm_compute;lia)
 ltac:(intros [|[|i]];cbn[v nth];first[assumption|destruct i;apply zero]))as price.
 rewrite ArithmeticCallSyntax.invoke_subst in price;eapply transitive;[exact price|exact(and_left _ _ _(and_right _ _ _ F))].
Qed.
Lemma rec G a d n D E (I:derives G(past(both 2 schema)a d))(lt:derives G(Le(Succ n)d))
 (W:derives G(VariablePremises.wf(a 0)(a 1)n D E)):derives G(raw(a 4)(a 5)Context[n;D]).
Proof.
 pose(x:=fun i=>nth i[D;E]Zero).
 pose proof(BoundedWalk.child _ 2 schema true a d n x I lt ltac:(intros [|[|j]] l;first[exact(ShiftFrame.field _ _ _ _ _ 1 W)|exact(ShiftFrame.field _ _ _ _ _ 2 W)|lia]))as goal.
 rewrite point in goal;exact(imp_elim _ _ _ goal W).
Qed.
Lemma advance G a d b (fund:derives G(subst_formula a(funded Var)))(I:derives G(past(both 2 schema)a d)):
 derives G(instance 2 schema b a d Var).
Proof.
 rewrite funded_sub in fund;rewrite point;apply imp_intro.
 match goal with |-derives (?w::?J) _=>pose(W:=here J w);pose(F:=under J w _ fund);pose(P:=under J w _ I)end.
 eapply(LocalRows.inspect _ _ _ _ _ DomainRow.contexts _ _ _ DomainRow.group DomainRow.context_family
 (source_six _ _ (base _ _ F)) W).
 intros op ok;destruct op;cbn in ok;try solve[exfalso;intuition discriminate];intros J f x m local fields children originals.
 all:pose(e:=mapped(rn f)a);pose proof(m _ F)as fm;rewrite funded_ren in fm;
 pose proof(m _ W)as w;rewrite VariablePremises.wf_ren in w;unfold ShiftFrame.raw;rewrite fact_rename.
 all:pose(budget:=fee J e _ _ fm(ShiftFrame.field _ _ _ _ _ 0 w)(ShiftFrame.field _ _ _ _ _ 1 w)).
 - eapply two_equal;[exact(fields 0)|exact(fields 1)|].
   apply ArithmeticContextConstructors.empty;[exact(scope_raw _ _(base _ _ fm))|].
   eapply left_equality;[|exact budget];apply ArithmeticCallCongruence.call_two_equal;[apply symmetry;exact(fields 0)|apply symmetry;exact(fields 1)].
 - pose(n:=x 0);pose(D:=x 1);pose(A:=x 3).
   pose proof(m _ P)as ih;rewrite past_ren in ih.
   pose(prev:=rec J e (rn f d)n D(x 2)ih ltac:(eapply right_equality;[exact(fields 0)|apply reflexive])(children 0 _ _ eq_refl)).
   pose(domain:=Resources.source _ _ _ _ _ fm(children 1 _ _ eq_refl)).
   eapply two_equal;[exact(fields 0)|exact(fields 1)|].
   apply ArithmeticContextConstructors.extension;[exact(scope_raw _ _(base _ _ fm))|exact prev|exact domain|].
   eapply left_equality;[|exact budget];apply ArithmeticCallCongruence.call_two_equal;[apply symmetry;exact(fields 0)|apply symmetry;exact(fields 1)].
Qed.
Theorem from_wf G a n D E (F:derives G(funded a))(W:derives G(VariablePremises.wf(a 0)(a 1)n D E)):
 derives G(raw(a 4)(a 5)Context[n;D]).
Proof.
 pose proof(BoundedWalk.all 2 schema(funded Var)small advance G a ltac:(rewrite funded_sub;exact F))as A.
 pose proof(all_elim _ _ n A)as cell;rewrite prop_inst in cell.
 pose(x:=fun j=>nth j[D;E]Zero).
 pose proof(BoundedWalk.read _ 2 schema true a n x cell ltac:(intros [|[|j]] l;first[exact(ShiftFrame.field _ _ _ _ _ 1 W)|exact(ShiftFrame.field _ _ _ _ _ 2 W)|lia]))as out.
 rewrite point in out;exact(imp_elim _ _ _ out W).
Qed.
Theorem from_typing G a n D E c u T g(F:derives G(funded a))(src:derives G(typed(a 0)(a 1)n D E c u T g)):
 derives G(raw(a 4)(a 5)Context[n;D]).
Proof. eapply from_wf;[exact F|exact(TypedContext.from_typing _ _ _ _ _ _ _ _ _ _ _ _ (source_six _ _(base _ _ F))src)]. Qed.
Print Assumptions from_wf.
Print Assumptions from_typing.
