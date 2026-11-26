(** Course-of-values induction for the actual output of a variable
    substitution into a member of the finite binder grammar. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRows ArithmeticBinderSkeletonGrammar
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticTypedSourcePackets ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticCallBounds ArithmeticPairDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks
 ArithmeticLocalAssignments ArithmeticClauseFormula ArithmeticPrefixRules ArithmeticClauseRenaming.
Module ArithmeticFusedPathDeclarationTreeReadClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation sub:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation mem:=ArithmeticFiniteComprehension.member.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation var:=(unary TVar). Local Abbreviation before:=ArithmeticInductionSyntax.before.
Local Abbreviation cap Q:=(Add(syntax_bound Q)(normal_bound Q)).
Definition point Q X t n k a raw h z:=Imp(Le t(normal_bound Q))(Imp(mem X t)(Imp(row Q n k(var a)t raw h z)(mem X z))).
Definition at_code Q X t:=ArithmeticBoundedQuantifierBlocks.alls 6(cap Q)(point(up_parameters 6 Q)(up 6 X)(up 6 t)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property Q X:=at_code(rename_parameters S Q)(shift_term X)(Var 0).
Lemma at_bounded Q X t:bounded(at_code Q X t).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,row,ArithmeticTypedSourcePackets.read;repeat first[apply bounded_imp|apply bounded_and|apply ArithmeticBoundedDigits.digit_bounded|apply fact_bounded|constructor]. Qed.
Lemma point_ren Q X t n k a raw h z f:rename_formula f(point Q X t n k a raw h z)=point(rename_parameters f Q)(rn f X)(rn f t)(rn f n)(rn f k)(rn f a)(rn f raw)(rn f h)(rn f z).
Proof. unfold point;cbn[rename_formula];rewrite !ArithmeticFiniteSetActions.member_rename,ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_sub Q X t n k a raw h z f:subst_formula f(point Q X t n k a raw h z)=point(subst_parameters f Q)(sub f X)(sub f t)(sub f n)(sub f k)(sub f a)(sub f raw)(sub f h)(sub f z).
Proof. unfold point,row;cbn[subst_formula];rewrite !ArithmeticFiniteSetActions.member_subst,fact_subst,ArithmeticTypedSourcePackets.read_subst;reflexivity. Qed.
Lemma at_ren Q X t f:rename_formula f(at_code Q X t)=at_code(rename_parameters f Q)(rn f X)(rn f t).
Proof. unfold at_code;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_sub Q X t f:subst_formula f(at_code Q X t)=at_code(subst_parameters f Q)(sub f X)(sub f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma property_inst Q X t:inst t(property Q X)=at_code Q X t.
Proof. unfold property,inst;rewrite at_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren Q X f:rename_formula(lift_rename f)(property Q X)=property(rename_parameters f Q)(rn f X).
Proof. unfold property;rewrite at_ren,parameters_shift,ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma past Q X:ArithmeticInductionSyntax.past(property Q X)=before(property(rename_parameters S Q)(shift_term X))(Var 0).
Proof. unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;reflexivity. Qed.
Definition use G Q X t n k a raw h z (all:derives G(at_code Q X t))(size:derives G(Le t(normal_bound Q)))(keep:derives G(mem X t))(op:derives G(row Q n k(var a)t raw h z)):derives G(mem X z).
Proof.
 pose(f:=fun i=>nth i[z;h;raw;a;k;n]Zero).
 pose(rf:=fun i=>ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i(and_right _ _ _ op)).
 pose(sf:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;var a;t;raw]i(and_left _ _ _ op))).
 assert(name:derives G(Le a(syntax_bound Q)))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact(sf 1)]).
 assert(bounds:forall i,i<6->derives G(Le(f i)(cap Q))).
 {intros [|[|[|[|[|[|i]]]]]] hi;try lia;first[eapply transitive;[first[exact(rf 3)|exact(rf 2)|exact(rf 1)|exact(rf 0)]|apply ArithmeticDigitBounds.extend_left]|
 eapply transitive;[first[exact name|exact(sf 0)]|apply ArithmeticAdditionCancellation.extend_right]]. }
 pose proof(ArithmeticUniversalBlocks.assigned 6 G _ _ f bounds all)as v;rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in v.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ v size)keep)op).
Qed.
Definition child G Q X t s (ih:derives G(before(property Q X)t))(less:derives G(Le(Succ s)t)):derives G(at_code Q X s).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ ih less)as h;rewrite property_inst in h;exact h. Qed.
End ArithmeticFusedPathDeclarationTreeReadClock.
Print Assumptions ArithmeticFusedPathDeclarationTreeReadClock.use.
