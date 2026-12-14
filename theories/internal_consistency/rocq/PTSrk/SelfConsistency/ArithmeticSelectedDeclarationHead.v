(** At a new binder the zero-index classifier is the actual single shift
    of the domain. Construct its lookup, its original typing and its grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceTransfer ArithmeticTypedSourceWeakening ArithmeticSelectedDeclarations ArithmeticSelectedDeclarationTransport ArithmeticTypedOffsetPrefix
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier
 ArithmeticTypedInsertion ArithmeticTypingShiftWitnesses ArithmeticTypingShift ArithmeticShiftOutputSyntax ArithmeticContextSerialization ArithmeticSerializationBounds
 ArithmeticSubstitutionTransportCarrier ArithmeticLookupConstructors ArithmeticLookupShiftCarrier ArithmeticSourceModelWitnesses ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticSelectedDeclarationHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Module S:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source.
Local Abbreviation dst:=ArithmeticTypedSourceWeakening.target.
Local Abbreviation base:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation tracks:=ArithmeticSelectedDeclarations.tracks.
Local Abbreviation rn:=rename_term.
Definition inputs S1 F Y:=And (S.conditions S1) (And (inc Y (src S1)) (And (inc (dst S1) (base F)) (ArithmeticTypingOffsetSetup.conditions F))).
Lemma inputs_ren S1 F P f:rename_formula f (inputs S1 F P)=inputs (S.rename_parameters f S1) (O.rename_parameters f F) (rename_parameters f P).
Proof. unfold inputs;cbn [rename_formula];rewrite S.conditions_rename,!ArithmeticTypedSourceTransfer.includes_rename,ArithmeticTypingOffsetSetup.conditions_rename;reflexivity. Qed.
Definition lookup G S1 n D A z v u (M:derives G (S.conditions S1))
 (TY:derives G (typing (src S1) n D A (Sort z))) (N:derives G (normal (src S1) n A)) (V:derives G (number (src S1) z v))
 (SH:derives G (fact (S.shift_table S1) (Succ (S.shift_bound S1)) Shift [Zero;A;u])):
 derives G (And (ArithmeticTypedEnvironmentSyntax.lookup (dst S1) (Ext D A) Zero u)
 (And (typing (dst S1) (Succ n) (Ext D A) u (Sort z)) (ArithmeticTypedSourceLeafPackets.wf (dst S1) (Succ n) (Ext D A)))).
Proof.
 pose proof (ArithmeticTypedInsertion.construct _ S1 n D A z v M TY N V) as ext.
 pose proof (ArithmeticTypingShiftWitnesses.classifier _ S1 n D A z v Zero M (zero _ _) TY V) as cz.
 pose proof (ArithmeticTypingShift.typing_transport _ S1 n D A (Sort z) Zero (Ext D A) u (Sort z) M TY (and_left _ _ _ ext) SH cz) as ty.
 apply and_intro;[|apply and_intro;[eapply and_right;exact ty|eapply and_left;exact ty]].
 eapply ArithmeticLookupConstructors.zero;[exact (S.target_original _ _ M)| |exact (ArithmeticTypingShiftCarrier.shifted_fact _ S1 Shift _ M SH)|].
 - eapply ArithmeticContextSerialization.context_code;[exact (S.replacement_original _ _ M)|exact (S.target_original _ _ M)| |
   exact (ArithmeticTypingShiftCarrier.typed_context _ S1 n D A (Sort z) M TY)].
   eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;exact (ArithmeticTypingShiftCarrier.replacement_shift_bound _ S1 M)|].
   eapply ArithmeticSubstitutionTransportCarrier.serialization_capacity;exact (ArithmeticTypingShiftModels.substitution_capacity _ S1 M).
 - eapply transitive;[eapply (ArithmeticLookupShiftCarrier.triple_bound _ Lookup (S.context_bound S1));[|apply zero|]|].
   + apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Context [Succ n;Ext D A] 1 (and_left _ _ _ (and_right _ _ _ ext))).
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Shift [Zero;A;u] 2 SH)|exact (S.shift_context_capacity _ _ M)].
   + eapply transitive;[|exact (ArithmeticTypingShiftModels.lookup_target_capacity _ _ M)].
     eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Qed.
Definition vars n D U z (i:nat):=match i with 0=>n|1=>D|4=>U|5=>z|_=>Zero end.
Theorem introduce G S1 F Y n D A z v (M:derives G (inputs S1 F Y))
 (N:derives G (normal Y n A)) (T:derives G (sorted Y n D A z v)):derives G (tracks F (Succ n) (Ext D A) Zero v).
Proof.
 pose proof (and_left _ _ _ M) as ms;pose proof (and_left _ _ _ (and_right _ _ _ M)) as i.
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ Y (src S1) ArithmeticNormalizedProgram.Typing _ i (and_left _ _ _ T)) as ty.
 pose proof (ArithmeticTypingShiftCarrier.subject_shift _ S1 n D A (Sort z) Zero ms (zero _ _) ty) as ex.
 eapply ex_elim;[exact ex|].
 match goal with |-derives (?a::?k) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G a) end.
 unfold shift_formula;rewrite ArithmeticSelectedDeclarations.tracks_ren,ArithmeticBinaryConstructors.binary_rename.
 pose (P:=S.rename_parameters Datatypes.S S1);pose (U:=O.rename_parameters Datatypes.S F);pose (Y0:=rename_parameters Datatypes.S Y).
 pose proof (m _ M) as mm;rewrite inputs_ren in mm;pose proof (m _ T) as tt;rewrite sorted_rename in tt.
 pose proof (m _ N) as nn;rewrite normal_rename in nn.
 pose proof (and_left _ _ _ mm) as mp;pose proof (and_left _ _ _ (and_right _ _ _ mm)) as io.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ mm))) as ii;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mm))) as ofr.
 pose proof (ArithmeticTypedSourceTransfer.numeric _ Y0 (src P) Natural _ io (and_right _ _ _ tt)) as nv.
 match goal with |-derives ?J _=>assert (C:derives J (And (ArithmeticTypedEnvironmentSyntax.lookup (dst P) (Ext (shift_term D) (shift_term A)) Zero (Var 0))
 (And (typing (dst P) (Succ (shift_term n)) (Ext (shift_term D) (shift_term A)) (Var 0) (Sort (shift_term z)))
 (ArithmeticTypedSourceLeafPackets.wf (dst P) (Succ (shift_term n)) (Ext (shift_term D) (shift_term A)))))) end.
 { eapply lookup;[exact mp|exact (ArithmeticTypedSourceTransfer.auxiliary _ Y0 (src P) ArithmeticNormalizedProgram.Typing _ io (and_left _ _ _ tt))|
 exact (ArithmeticTypedSourceTransfer.auxiliary _ Y0 (src P) ArithmeticNormalizedProgram.Normal _ io nn)|exact nv|do 2 eapply and_right;apply here]. }
 eapply (ArithmeticSelectedDeclarations.close _ U _ _ _ _ (vars (Succ (shift_term n)) (Ext (shift_term D) (shift_term A)) (Var 0) (shift_term z)));[apply zero|].
 apply and_intro;[apply arithmetic,addition_zero|apply and_intro;[apply arithmetic,addition_zero|apply and_intro]].
 - eapply ArithmeticTypedOffsetPrefix.initial;[exact ofr|exact (ArithmeticTypedSourceTransfer.auxiliary _ (dst P) (base U) ArithmeticNormalizedProgram.Wf _ ii (and_right _ _ _ (and_right _ _ _ C)))].
 - apply and_intro;[exact (ArithmeticTypedSourceTransfer.numeric _ (dst P) (base U) Lookup _ ii (and_left _ _ _ C))|apply and_intro].
   + exact (ArithmeticTypedSourceTransfer.auxiliary _ (dst P) (base U) ArithmeticNormalizedProgram.Typing _ ii (and_left _ _ _ (and_right _ _ _ C))).
   + exact (ArithmeticTypedSourceTransfer.numeric _ (dst P) (base U) Natural _ ii (ArithmeticTypingShiftCarrier.old_fact _ P Natural _ mp nv)).
Qed.
End ArithmeticSelectedDeclarationHead.
Print Assumptions ArithmeticSelectedDeclarationHead.introduce.
