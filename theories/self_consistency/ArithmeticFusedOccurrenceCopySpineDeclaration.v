(** A left-spine origin contains the actual original declaration of
    its terminal variable, at its own type in the unchanged context.
    The variable can occur under arbitrarily many applications. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticPrefixVariableSyntax ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticFusedOccurrenceCopySpinePrefix ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOccurrenceCopySpineDeclaration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp). Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation prefix:=ArithmeticFusedOccurrenceCopySpinePrefix.prefix.
Definition decl X n D v T:=ArithmeticPrefixVariableSyntax.entry(syntax_bound(obs X))(syntax_table(obs X))(normal_bound(obs X))n D v T.
Definition size X B:=Add B(syntax_bound(obs X)).
Definition point X n D B t v T:=And(Le v B)(And(prefix B v t)(decl X n D v T)).
Definition found X n D B t:=exists_block 2(size X B)(point(lift 2 X)(up 2 n)(up 2 D)(up 2 B)(up 2 t)(Var 1)(Var 0)).
Lemma point_ren X n D B t v T f:rename_formula f(point X n D B t v T)=point(ren f X)(rn f n)(rn f D)(rn f B)(rn f t)(rn f v)(rn f T).
Proof. unfold point,decl;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopySpinePrefix.prefix_ren,ArithmeticPrefixVariableSyntax.entry_rename;reflexivity. Qed.
Lemma point_sub X n D B t v T f:subst_formula f(point X n D B t v T)=point(sub f X)(st f n)(st f D)(st f B)(st f t)(st f v)(st f T).
Proof. unfold point,decl;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopySpinePrefix.prefix_sub,ArithmeticPrefixVariableSyntax.entry_subst;reflexivity. Qed.
Lemma found_ren X n D B t f:rename_formula f(found X n D B t)=found(ren f X)(rn f n)(rn f D)(rn f B)(rn f t).
Proof. unfold found;rewrite block_rename,point_ren,ren_lift,!up_rename;reflexivity. Qed.
Lemma found_sub X n D B t f:subst_formula f(found X n D B t)=found(sub f X)(st f n)(st f D)(st f B)(st f t).
Proof. unfold found;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,sub_lift,!lifted_up;reflexivity. Qed.
Lemma found_bounded X n D B t:bounded(found X n D B t).
Proof. apply exists_bounded,bounded_and;[apply bounded_le|apply bounded_and;[apply ArithmeticFusedOccurrenceCopySpinePrefix.prefix_bounded|apply ArithmeticPrefixVariableSyntax.entry_bounded]]. Qed.
Definition type_bound G X n D v T(H:derives G(decl X n D v T)):derives G(Le T(syntax_bound(obs X))).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise.
 match goal with |-derives (?A::?J) _=>pose(f:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (here J A))));eapply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 2 f)end. Defined.
Definition introduce G X n D B t v T(V:derives G(point X n D B t v T)):derives G(found X n D B t).
Proof.
 pose(s:=fun i=>nth i[T;v]Zero);pose(vb:=and_left _ _ _ V);pose(ty:=and_right _ _ _ (and_right _ _ _ V)).
 eapply(ArithmeticWitnessAssignments.witnesses G 2(size X B)_ s).
 - intros [|[|i]] b;[eapply transitive;[exact(type_bound G X n D v T ty)|apply ArithmeticDigitBounds.extend_left]|eapply transitive;[exact vb|apply ArithmeticAdditionCancellation.extend_right]|lia].
 - rewrite point_sub,assign_lift,!assign_up;exact V.
Defined.
Theorem at_variable G X n D B v T(H:derives G(decl X n D v T))(V:derives G(Le v B)):derives G(found X n D B v).
Proof. eapply introduce;apply and_intro;[exact V|apply and_intro;[apply ArithmeticFusedOccurrenceCopySpinePrefix.head|exact H]]. Qed.
Definition open_found G X n D B t Z(H:derives G(found X n D B t))(go:forall J g v T,ext G J g->derives J(point(ren g X)(rn g n)(rn g D)(rn g B)(rn g t)v T)->derives J(rename_formula g Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;eapply(go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Theorem append G X n D B f x(S:derives G(Le(app f x)B))(F:derives G(found X n D B f)):derives G(found X n D B(app f x)).
Proof.
 eapply open_found;[exact F|];intros J g v T mv inp;rewrite found_ren,ArithmeticBinaryConstructors.binary_rename;pose proof(mv _ S)as b;cbn [rename_formula]in b;rewrite ArithmeticBinaryConstructors.binary_rename in b.
 eapply introduce;apply and_intro;[eapply and_left;exact inp|apply and_intro;[eapply ArithmeticFusedOccurrenceCopySpinePrefix.append;[exact b|eapply and_left;eapply and_right;exact inp]|eapply and_right;eapply and_right;exact inp]].
Qed.
Theorem change G X n D B t u(E:derives G(Eq t u))(H:derives G(found X n D B t)):derives G(found X n D B u).
Proof. pose proof(eq_subst G t u(found(ren S X)(shift_term n)(shift_term D)(shift_term B)(Var 0))E)as c;unfold inst in c;rewrite !found_sub,!sub_shift,!instantiate_shift_term in c;exact(c H). Qed.
End ArithmeticFusedOccurrenceCopySpineDeclaration.
Print Assumptions ArithmeticFusedOccurrenceCopySpineDeclaration.append.
