(** The outer physical application uses rank-one replacements for the
    codomain, argument, and result classifier in dependent substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticTypedModelSyntax
 ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticNormalReadIdentity ArithmeticJointStructuralCases
 ArithmeticJointApplicationAssembly ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureBinderReturn
 ArithmeticFusedFutureTypedBinder ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureSourceReserve
 ArithmeticFusedFutureWindow ArithmeticFusedZeroHead ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroApplicationClosure
 ArithmeticFusedReentryCarrier ArithmeticFusedCapturedNumerics ArithmeticWorkerConstructionSetup ArithmeticFusedSpineBinder
 ArithmeticFusedIndexedSlotsPromotion ArithmeticFusedIndexedApplicationRead ArithmeticFusedIndexedNestedNeutralModels
 ArithmeticElementaryNaturalityResult ArithmeticElementaryNormalTypeNaturality ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.
Module ArithmeticFusedIndexedNestedNeutralRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module M:=ArithmeticFusedIndexedNestedNeutralModels.ArithmeticFusedIndexedNestedNeutralModels.
Module I:=ArithmeticFusedIndexedApplicationRead.ArithmeticFusedIndexedApplicationRead.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module N:=ArithmeticElementaryNaturalityResult.ArithmeticElementaryNaturalityResult.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort). Local Abbreviation one:=(Succ Zero). Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation H0 s rt nt wt it:=(ArithmeticTypedModelSyntax.instance (ArithmeticFusedReentryCarrier.terminal (ArithmeticFusedCapturedNumerics.carrier s)) rt nt wt it).
Local Abbreviation cap:=ArithmeticFusedZeroApplicationClosure.capacity.
Local Abbreviation rd:=ArithmeticFusedZeroTypedApplication.read. Local Abbreviation nf:=ArithmeticFusedFutureFamilyBinder.normal.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition fields size R T n k E Y B u raw cls Z U V cert (i:nat):=match i with
 |12|13|14=>one|_=>I.args size R T n k E Y B u raw cls Z U V cert i end.
Section Physical.
Context (G:list formula) (s:setup) (v:frame) (w box:term) (ready:C.ready G s v w box)
 (a:nat->term) (rt nt wt it:term) (H:=H0 s rt nt wt it)
 (A B f u cls raw cert quote readu b X Y Z U V:term)
 (mh:derives G (conditions H)) (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v a)))
 (moved:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v A X a Y))
 (head:derives G (typing (origin s) (arity v) (domain v) f (pi A B)))
 (arg:derives G (typing (origin s) (arity v) (domain v) u A))
 (cod:derives G (typing (origin s) (Succ (arity v)) (ext (domain v) A) B (sort b)))
 (normal:derives G (nf s (arity v) (app f u))) (ru:derives G (rd (origin s) (arity v) u quote readu))
 (sub:derives G (fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Substitute [Zero;readu;B;raw]))
 (rs:derives G (rd (origin s) (arity v) raw cert cls))
 (prod:derives G (replaced (K s) one (depth v) (env v) (pi A B) (pi X Z)))
 (ra:derives G (replaced (K s) one (depth v) (env v) u U)) (rv:derives G (replaced (K s) one (depth v) (env v) cls V)).
Let old:=C.facts ready C.Started. Let mo:=C.facts ready C.OriginModel.
Definition at_tables size R T (sm:derives G (model size R (Succ size)))
 (nm:derives G (ArithmeticNormalizedFacts.model size R (Succ size) T (Succ size))) (paid:derives G (Le (cap H) size)):
 derives G (N.result size R size T (depth v) U Z V).
Proof.
 pose (incl:=M.compact G s v w box ready rt nt wt it mh).
 pose (sx:=M.source_syntax G s rt nt wt it);pose (nx:=M.source_normal G s rt nt wt it).
 pose (scope:=M.source_scope G s rt nt wt it).
 pose (lifted:=M.compact_lift G s v w box ready A X Y a fresh moved).
 pose (sh:=and_left _ _ _ (and_left _ _ _ lifted)).
 pose (parts:=ArithmeticFusedSpineBinder.children G (K s) false one (depth v) (env v) Y A B X Z (and_left _ _ _ incl) sh prod).
 pose (nh:=M.normalized G s v w box ready rt nt wt it mh).
 pose (pi_nf:=nh _ _ (ArithmeticFusedFutureSourceNormality.classifier G s v _ _ _ _ mo old head)).
 pose (nb:=and_right _ _ _ (ArithmeticFusedZeroHead.children G H ArithmeticBinaryConstructors.PiNode (arity v) A B mh pi_nf)).
 pose (nu:=and_right _ _ _ (ArithmeticFusedZeroHead.children G H ArithmeticBinaryConstructors.AppNode (arity v) f u mh (nh _ _ normal))).
 pose (read1:=ArithmeticJointApplicationAssembly.normal_fact G (origin s) H ArithmeticNormalizedProgram.ReadN [arity v;u;quote;readu] mo mh sx nx).
 pose (eq:=ArithmeticNormalReadIdentity.readback_identity G true _ _ _ _ (arity v) u quote readu (normal_model _ _ mh) nu (read1 ru)).
 assert (ss:derives G (fact (syntax_table H) (Succ (syntax_bound H)) Substitute [Zero;u;B;raw])).
 { eapply ArithmeticFactTransport.transport;[|exact (ArithmeticJointStructuralCases.original_fact G (origin s) H Substitute _ mo mh sx sub)].
   split;[apply eq_reflexivity|split;[apply symmetry;exact eq|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply (N.construct G H (fields size R T (depth v)(arity v)(env v) Y B u raw cls Z U V cert)).
 unfold ArithmeticElementaryNormalTypeNaturality.inputs.
 apply and_intro;[exact mh|apply and_intro;[exact nb|apply and_intro;[exact nu|]]].
 apply and_intro;[exact (M.environment G s v w box ready rt nt wt it mh)|].
 apply and_intro;[eapply (ArithmeticFusedIndexedSlotsPromotion.export G (K s) H ArithmeticHereditaryProgram.EnvScope);[exact incl|field (C.facts ready C.Profile)]|].
 apply and_intro;[eapply (ArithmeticFusedIndexedSlotsPromotion.export G (K s) H ArithmeticHereditaryProgram.EnvScope);[exact incl|exact (and_right _ _ _ (and_left _ _ _ lifted))]|].
 apply and_intro;[eapply (ArithmeticFusedIndexedSlotsPromotion.export G (K s) H ArithmeticHereditaryProgram.EnvShift);[exact incl|exact sh]|].
 apply and_intro;[exact (ArithmeticFusedZeroTypedApplication.source_scope G H _ _ mh nu (I.scope_head G (origin s) H _ _ _ _ arg scope))|].
 apply and_intro;[exact (ArithmeticFusedZeroTypedApplication.source_scope G H _ _ mh nb (I.scope_head G (origin s) H _ _ _ _ cod scope))|].
 apply and_intro;[exact ss|apply and_intro;[exact (ArithmeticJointApplicationAssembly.normal_fact G (origin s) H _ _ mo mh sx nx rs)|]].
 apply and_intro;[eapply (ArithmeticFusedIndexedSlotsPromotion.export G (K s) H ArithmeticHereditaryProgram.Replace);[exact incl|exact (and_right _ _ _ parts)]|].
 apply and_intro;[eapply (ArithmeticFusedIndexedSlotsPromotion.export G (K s) H ArithmeticHereditaryProgram.Replace);[exact incl|exact ra]|].
 apply and_intro;[eapply (ArithmeticFusedIndexedSlotsPromotion.export G (K s) H ArithmeticHereditaryProgram.Replace);[exact incl|exact rv]|].
 apply and_intro;[exact sm|apply and_intro;[exact nm|apply and_intro;exact paid]].
Defined.
Definition at_frame:derives G (I.computed (target s) (depth v) U Z V).
Proof.
 pose (m:=ArithmeticFusedFutureWindow.prefix G s v old).
 eapply at_tables;[exact (ArithmeticTypingOffsetSetup.source_original _ _ m)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ m)|apply I.funding].
Defined.
End Physical.
End ArithmeticFusedIndexedNestedNeutralRead.
Print Assumptions ArithmeticFusedIndexedNestedNeutralRead.at_tables.
Print Assumptions ArithmeticFusedIndexedNestedNeutralRead.at_frame.
