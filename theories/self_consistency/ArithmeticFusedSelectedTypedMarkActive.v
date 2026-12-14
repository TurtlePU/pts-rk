(** Recover a recursively typed source judgment at a physical node.
    The two hidden fields are its actual original context and classifier.
    Both fit the finite bound by the original judgment's own table row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyInduction ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMark
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedTypedMarkActive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation size:=ArithmeticFusedSelectedTypedMark.size. Local Abbreviation pack:=ArithmeticFusedOccurrenceCopyInduction.pack.
Definition record0 Z V n t l D T:=ArithmeticCheckerFacts.fact Z(Succ V)Context[n;D;t;T;l].
Definition active(e:fs)n t l:=exists_block 2(e 5)(record0(up 2(e 4))(up 2(e 5))(up 2 n)(up 2 t)(up 2 l)(Var 1)(Var 0)).
Lemma value_ren Z V n t l D T f:rename_formula f(record0 Z V n t l D T)=record0(rn f Z)(rn f V)(rn f n)(rn f t)(rn f l)(rn f D)(rn f T).
Proof. apply ArithmeticCheckerFacts.fact_rename. Qed.
Lemma value_sub Z V n t l D T f:subst_formula f(record0 Z V n t l D T)=record0(st f Z)(st f V)(st f n)(st f t)(st f l)(st f D)(st f T).
Proof. apply ArithmeticCheckerFacts.fact_subst. Qed.
Lemma active_ren e n t l f:rename_formula f(active e n t l)=active(rr f e)(rn f n)(rn f t)(rn f l).
Proof. unfold active;rewrite ArithmeticBoundedClauseSyntax.block_rename,value_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma active_sub e n t l f:subst_formula f(active e n t l)=active(ss f e)(st f n)(st f t)(st f l).
Proof. unfold active;rewrite ArithmeticGroundHornSyntax.block_subst,value_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive(fun e _ n t l _ _=>active e n t l)
 (fun e d n t l g h=>ltac:(apply exists_bounded,ArithmeticCheckerFacts.fact_bounded))
 (fun e z d n t l g h eq=>ltac:(unfold active;rewrite(eq 4),(eq 5);reflexivity))
 (fun e d n t l g h f=>active_ren e n t l f)(fun e d n t l g h f=>active_sub e n t l f).
Definition fields X Z (j:nat):=match j with 0=>Z|_=>size X end.
Lemma fields_ren X Z f j:rr f(fields X Z)j=fields(ren f X)(rn f Z)j.
Proof. destruct j;[reflexivity|apply ArithmeticFusedSelectedTypedMark.size_ren]. Qed.
Definition activated G X Z p n D t T l(H:derives G(row X Z n D t T l)):derives G(active(pack 2 p(fields X Z))n t l).
Proof.
 unfold active;eapply(ArithmeticWitnessAssignments.witnesses G 2 _ _ (fun j=>match j with 0=>T|_=>D end)).
 - intros [|[|j]] b;try lia;apply ArithmeticDiscreteOrder.reflects;first[exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 3 H)|exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 1 H)].
 - rewrite value_sub,!ArithmeticLocalAssignments.assign_up;exact H.
Qed.
Definition open_row G X Z p n t l result (H:derives G(active(pack 2 p(fields X Z))n t l))
 (go:forall J f D T,mv G J f->derives J(row(ren f X)(rn f Z)(rn f n)D(rn f t)T(rn f l))->derives J(rename_formula f result)):derives G result.
Proof. eapply eliminate;[|exact H];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|].
 unfold row;rewrite <-ArithmeticFusedSelectedTypedMark.size_ren;apply here.
Qed.
End ArithmeticFusedSelectedTypedMarkActive.
Print Assumptions ArithmeticFusedSelectedTypedMarkActive.activated.
