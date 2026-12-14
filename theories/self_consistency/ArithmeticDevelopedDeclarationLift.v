(** Construct the hidden classifier of a newer retained variable from the
    declaration's stored read, before any read of its present type is given. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFactTransport ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetCarrier ArithmeticSelectedDeclarationTransport ArithmeticFusedSymbolicOffsetRoot
 ArithmeticCapturedBinderRows ArithmeticTypedSourcePackets ArithmeticSubstitutionFunctionality ArithmeticReadbackFunctionality ArithmeticFusedSymbolicLowerOffset
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetReadback ArithmeticOffsetReadbackBudget ArithmeticModelCarrier ArithmeticSourceModelWitnesses.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicDeclarationOrigin ArithmeticFusedSymbolicDeclarationPackage ArithmeticFusedSymbolicDeclarationMap
 ArithmeticFusedSymbolicVariableDepth ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticParallelPassObservation.
Module ArithmeticDevelopedDeclarationLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation get F E i a:=(fact(out_original F)(Succ(out_bound F))Lookup[E;i;a]).
Lemma composed F f g:rename_parameters g(rename_parameters f F)=rename_parameters (fun i=>g(f i))F.
Proof. unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply rename_term_comp. Qed.
Definition output G F n j u T V Z:=forall J f raw script,mv G J f->derives J(row (dst(rename_parameters f F))(rn f n)(rn f j)(rn f u)(rn f T)raw script(rn f V))->derives J(rename_formula f Z).
Definition known G F n j k d u t x h a u1 t1 x1 a1 Z
 (m:derives G(conditions F))(kj:derives G(Le k j))(jn:derives G(Le j n))(fit:derives G(Le d(amount F)))
 (su:derives G(sc F n u))(st:derives G(sc F(Succ n)t))(old:derives G(row (src F)n j u t x h a))
 (wu:derives G(off F k d u u1))(wt:derives G(off F k d t t1))(wx:derives G(off F k d x x1))(wa:derives G(off F k d a a1))
 (go:output G F (Add n d)(Add j d)u1 t1 a1 Z):derives G Z.
Proof.
 pose (input:=and_right _ _ _ old).
 pose (sx:=scope_input_fact _ _ _ _ m (ArithmeticTypingOffsetCarrier.readback_scope G false F n x h a m input)).
 pose (low:=ArithmeticFusedSymbolicLowerOffset.substitute_transport G (substitutions F)n j k u t x d u1 t1 x1
 (substitution_conditions _ _ m)kj jn su st sx (scope_input_fact _ _ _ _ m (old_scope_fact _ _ _ _ m (and_left _ _ _ old)))
 (transitive _ _ _ _ fit (amount_input_bound _ _ m))wu wt wx).
 pose (mm:=target_original G F m).
 pose (op:=ArithmeticModelCarrier.original_fact G _ _ _ _ Substitute [Add j d;u1;t1;x1](substitution_capacity G F m)
 (ArithmeticOffsetSubstitutionSetup.target_model _ _ (substitution_conditions _ _ m)) mm low).
 pose (w:=ArithmeticOffsetReadback.from_readback G (standards F)(src_bound F)(src_original F)(src_aux F)n k d x h a x1 a1
 (out_bound F)(out_original F)(out_aux_bound F)(out_aux F)(standard_conditions _ _ m)(readback_preconditions _ _ m)(source_original _ _ m)
 (source_auxiliary _ _ m)(readback_input_capacity _ _ m)(transitive _ _ _ _ kj jn)(transitive _ _ _ _ fit (amount_capacity _ _ m))
 input wx wa mm (target_auxiliary _ _ m)(readback_syntax_capacity _ _ m)(readback_auxiliary_capacity _ _ m)).
 eapply ex_elim;[exact w|].
 match goal with |-derives (?E::?C) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder G E);
 pose (first:=and_right _ _ _ (here C E)) end.
 eapply(go _ S (rn S x1)(Var 0)mv);apply and_intro;[pose proof(mv _ op) as rr;rewrite fact_rename in rr;exact rr|exact first].
Qed.
Definition construct G F n j k d u t x h a u1 t1 a1 Z
 (m:derives G(conditions F))(kj:derives G(Le k j))(jn:derives G(Le j n))(fit:derives G(Le d(amount F)))
 (su:derives G(sc F n u))(st:derives G(sc F(Succ n)t))(old:derives G(row (src F)n j u t x h a))
 (wu:derives G(off F k d u u1))(wt:derives G(off F k d t t1))(wa:derives G(off F k d a a1))
 (go:output G F (Add n d)(Add j d)u1 t1 a1 Z):derives G Z.
Proof.
 pose (sx:=scope_input_fact _ _ _ _ m (ArithmeticTypingOffsetCarrier.readback_scope G false F n x h a m (and_right _ _ _ old))).
 eapply ArithmeticFusedSymbolicLowerOffset.choose;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G(substitutions F)n k d x (substitution_conditions _ _ m)
 (transitive _ _ _ _ fit (amount_input_bound _ _ m))(transitive _ _ _ _ kj jn)sx)|].
 intros J f x1 mv wx. pose proof(mv _ m) as mf;rewrite conditions_rename in mf.
 pose proof(mv _ old) as source;rewrite ArithmeticCapturedBinderRows.row_ren in source.
 pose proof(mv _ su) as s0;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in s0.
 pose proof(mv _ st) as s1;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in s1.
 pose proof(mv _ wu) as ou;rewrite ArithmeticTypingOffsetOrigin.offset_rename in ou.
 pose proof(mv _ wt) as ot;rewrite ArithmeticTypingOffsetOrigin.offset_rename in ot.
 pose proof(mv _ wa) as oa;rewrite ArithmeticTypingOffsetOrigin.offset_rename in oa.
 eapply(known J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mf (mv _ kj)(mv _ jn)(mv _ fit)s0 s1 source ou ot wx oa).
 intros K g raw script more v;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite composed in v.
 change (derives K(row (dst(rename_parameters (fun i=>g(f i))F))(rn g(rn f(Add n d)))(rn g(rn f(Add j d)))(rn g(rn f u1))(rn g(rn f t1))raw script(rn g(rn f a1)))) in v.
 repeat rewrite rename_term_comp in v;exact(go K (fun i=>g(f i))raw script(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv more)v).
Qed.
Definition placed G F p d n j u T V Z (m:derives G(conditions F))(cap:derives G(Le d(amount F)))
 (loc:derives G(ArithmeticFusedSymbolicDeclarationOrigin.place F p d n j u T V))(go:output G F n j u T V Z):derives G Z.
Proof.
 pose(b:=and_left _ _ _ loc);pose(ne:=and_left _ _ _ (and_right _ _ _ loc));pose(je:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc))).
 eapply(construct G F (p 0)(p 1)Zero d (p 2)(p 3)(p 4)(p 5)(p 6)u T V Z m (zero G _));[eapply and_left;exact b|exact cap|eapply and_left;eapply and_right;exact b|
 eapply and_left;do 2 eapply and_right;exact b|do 3 eapply and_right;exact b|eapply and_left;do 3 eapply and_right;exact loc|
 eapply and_left;do 4 eapply and_right;exact loc|do 5 eapply and_right;exact loc|].
 intros J f y script mv actual;eapply(go J f y script mv);pose(e1:=mv _ ne);pose(e2:=mv _ je).
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ actual)| |exact(and_right _ _ _ actual)];repeat first[split|apply eq_reflexivity|apply symmetry;exact e1|apply symmetry;exact e2|exact e1|exact e2|exact tt].
Qed.
End ArithmeticDevelopedDeclarationLift.
Print Assumptions ArithmeticDevelopedDeclarationLift.placed.
