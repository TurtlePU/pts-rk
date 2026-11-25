(** The actual classifier of a freshly bound variable is the ordinary
    shift of the normalized annotation. Both source shifts and the later
    classifier readback can come from the physical captured rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCapturedBinderRows ArithmeticFusedSymbolicOffsetRead ArithmeticFusedSymbolicLowerOffset
 ArithmeticFusedSymbolicOffsetRoot ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetInsertion
 ArithmeticSelectedDeclarationTransport ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetShiftExtension
 ArithmeticFixedOriginOperations ArithmeticOffsetShiftCoherence ArithmeticModelCarrier ArithmeticTypingOffsetCarrier ArithmeticHereditaryNormalSetup ArithmeticSelectedVariableClassifier ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicFreshClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Local Abbreviation rn:=rename_term. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation one:=(Succ Zero).
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation oldshift F a b:=(fact(src_original F)(Succ(src_bound F))Shift[Zero;a;b]).
Local Abbreviation newshift F a b:=(fact(out_original F)(Succ(out_bound F))Shift[Zero;a;b]).
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition single G F n t T (m:derives G(conditions F))(fit:derives G(Le one(amount F)))(st:derives G(sc F n t))(sh:derives G(oldshift F t T)):derives G(off F Zero one t T).
Proof.
 pose (P:=substitutions F);pose (ms:=substitution_conditions _ _ m).
 eapply (ArithmeticOffsetShiftExtension.advance G P n Zero Zero t t T);[exact ms|exact (transitive _ _ _ _ fit (amount_input_bound _ _ m))|apply zero|exact st|
 exact (ArithmeticFixedOriginOperations.zero_offset _ _ _ _ m st)|].
 eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[exact (source_input_bound _ _ m)|exact (ArithmeticOffsetSubstitutionCarrier.source_to_raw _ _ ms)]|
 exact (source_original _ _ m)|exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ ms)|exact sh].
Qed.
Definition increment G n:derives G(Eq (Succ n)(Add n one)).
Proof. apply symmetry;eapply transitivity;[apply arithmetic,addition_successor|apply successor,arithmetic,addition_zero]. Qed.
Definition fresh G F n j u t raw h a U D T y l V (m:derives G(conditions F))(fit:derives G(Le one(amount F)))(jn:derives G(Le j n))
 (su:derives G(sc F n u))(st:derives G(sc F(Succ n)t))(old:derives G(row (src F)n j u t raw h a))
 (sh:derives G(oldshift F u U))(lk:derives G(fact(src_original F)(Succ(src_bound F))Lookup[xt D t;Zero;T]))
 (actual:derives G(row (dst F)(Succ n)(Succ j)U T y l V)):derives G(newshift F a V).
Proof.
 pose (shiftT:=ArithmeticSelectedVariableClassifier.zero_shift G (src_bound F)(src_original F)D t T (source_original _ _ m)lk).
 pose (ou:=single G F n u U m fit su sh). pose (ot:=single G F (Succ n)t T m fit st shiftT).
 assert (aligned:derives G(row (dst F)(Add n one)(Add j one)U T y l V)).
 { pose (ne:=increment G n);pose(je:=increment G j). apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ actual)| |exact (and_right _ _ _ actual)];eqs. }
 pose (ms:=substitution_conditions _ _ m).
 pose (sa:=scope_input_fact _ _ _ _ m (ArithmeticTypingOffsetCarrier.readback_scope G true F n raw h a m (and_right _ _ _ old))).
 pose (o0:=ArithmeticFixedOriginOperations.zero_offset _ _ _ _ m sa).
 eapply ArithmeticFusedSymbolicLowerOffset.choose;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G (substitutions F)n Zero one a ms
 (transitive _ _ _ _ fit (amount_input_bound _ _ m))(zero _ _)sa)|].
 intros J f a1 mv oa;rewrite fact_rename.
 pose (P:=rename_parameters f F). pose proof(mv _ m) as ready;rewrite conditions_rename in ready. pose (mp:=substitution_conditions _ _ ready).
 pose proof(mv _ old) as line;rewrite ArithmeticCapturedBinderRows.row_ren in line. pose proof(mv _ aligned) as after;rewrite ArithmeticCapturedBinderRows.row_ren in after.
 pose proof(mv _ ou) as ux;rewrite ArithmeticTypingOffsetOrigin.offset_rename in ux. pose proof(mv _ ot) as tx;rewrite ArithmeticTypingOffsetOrigin.offset_rename in tx.
 pose proof(mv _ o0) as az;rewrite ArithmeticTypingOffsetOrigin.offset_rename in az.
 pose proof(mv _ su) as s0;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in s0. pose proof(mv _ st) as s1;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in s1.
 pose (e:=ArithmeticFusedSymbolicOffsetRead.compare J P(rn f n)(rn f j)Zero one(rn f u)(rn f t)(rn f raw)(rn f h)(rn f a)(rn f U)(rn f T)a1(rn f y)(rn f l)(rn f V)
 ready (zero _ _)(mv _ jn)(mv _ fit)s0 s1 line ux tx oa after).
 pose (s:=ArithmeticOffsetShiftCoherence.adjacent J (ArithmeticOffsetSubstitutionSetup.coherence(substitutions P))Zero Zero(rn f a)(rn f a)a1 (coherence_conditions _ _ ready)az oa).
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (ArithmeticTypingOffsetInsertion.raw_target _ _ ready)
 (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ mp)(target_original _ _ ready)s)];eqs.
Qed.
End ArithmeticFusedSymbolicFreshClassifier.
Print Assumptions ArithmeticFusedSymbolicFreshClassifier.fresh.
