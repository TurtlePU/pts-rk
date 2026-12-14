(** Construct both actual prefix extensions from the declaration premises.
    The destination scope model is constructed and eliminated internally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypedOffsetPrefix
 ArithmeticJointWorkerData ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftPrefix ArithmeticBinderPrefixConstruction ArithmeticBinderPrefixes ArithmeticSupportedPrefixCapacity.
Module ArithmeticBinderPrefixesConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Section CoveredDeclarations.
Context (G:list formula) (N:ArithmeticHereditaryNormalSetup.parameters)
 (L C:term) (P Q:ArithmeticTypingOffsetParameters.parameters) (h V D:term).
Context (m Cb n Db d k E l F r Z A T a av:term)
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P h V D))
 (CQ:derives G (ArithmeticSupportedPrefixCapacity.capacity Q h V D))
 (DH:derives G (Le (Succ d) h)) (EC:derives G (Le E C)) (FC:derives G (Le F C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (SB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound N) V))
 (NB:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound N) V))
 (CB:derives G (Le (ArithmeticTypingOffsetParameters.src_bound P) V))
 (WP:derives G (fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [m;Cb]))
 (WQ:derives G (fact (ArithmeticTypingOffsetParameters.src_aux Q) (Succ (ArithmeticTypingOffsetParameters.src_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (HP:derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db d k E l F))
 (TA:derives G (fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;E;A;unary TSort a]))
 (NA:derives G (fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [k;A]))
 (NV:derives G (fact (ArithmeticTypingOffsetParameters.src_original P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) Natural [a;av]))
 (TT:derives G (fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [l;F;T;unary TSort a]))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N l Z)).
Definition construct_covered (SQ:derives G (fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) Context [n;Db])) : derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db (Succ d)
 (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T)).
Proof.
 pose proof (and_left _ _ _ HP) as HK.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as HL.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as PS.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as PT.
 assert (NQ:derives G (fact (ArithmeticTypingOffsetParameters.out_original Q)
 (Succ (ArithmeticTypingOffsetParameters.out_bound Q)) Natural [a;av])).
 { eapply ArithmeticModelCarrier.original_fact;
   [|exact (ArithmeticTypingOffsetSetup.source_original G P MP)|exact (ArithmeticTypingOffsetModels.target_original G Q MQ)|exact NV].
   eapply transitive;[exact CB|exact (ArithmeticSupportedPrefixCapacity.helper_original G Q h V D MQ CQ)]. }
 eapply ArithmeticBinderPrefixes.extend;[exact HP| |].
 - eapply (ArithmeticSupportedLiftPrefix.source_covered G N L C P h V D m Cb d E r l Z A T a av);
   [exact MP|exact CP|exact DH|exact EC|exact UD|exact HW|exact WP|exact PS| | |exact NV].
   + eapply ArithmeticBinderPrefixes.first;[exact HK|exact TA].
   + eapply ArithmeticBinderPrefixes.first;[exact HK|exact NA].
 - eapply (ArithmeticBinderPrefixConstruction.construct_covered G N L C Q h V D n Db d F r Z A T a av);
   [exact MQ|exact CQ|exact MN|exact DH|exact FC|exact UD|exact SB|exact NB| | |exact SQ|exact PT| |exact NQ].
   + eapply ArithmeticBinderPrefixes.second;[exact HL|exact HW].
   + eapply ArithmeticBinderPrefixes.first;[exact HL|exact NE].
   + eapply ArithmeticBinderPrefixes.first;[exact HL|exact TT].
Defined.
End CoveredDeclarations.

Section Declarations.
Context (G:list formula) (N:ArithmeticHereditaryNormalSetup.parameters)
 (L C Cs Rs Ns Ct Rt Nt h V D:term) (p q:nat->term).
Let P:=ArithmeticSupportedLiftNumerics.selected Cs Rs Ns h V D p.
Let Q:=ArithmeticSupportedLiftNumerics.selected Ct Rt Nt h V D q.
Context (m Cb n Db d k E l F r Z A T a av:term)
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (DH:derives G (Le (Succ d) h)) (EC:derives G (Le E C)) (FC:derives G (Le F C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (SB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound N) V))
 (NB:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound N) V))
 (CB:derives G (Le Cs V))
 (WP:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [m;Cb]))
 (WQ:derives G (fact Nt (Succ Ct) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (HP:derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db d k E l F))
 (TA:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;E;A;unary TSort a]))
 (NA:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [k;A]))
 (NV:derives G (fact Rs (Succ Cs) Natural [a;av]))
 (TT:derives G (fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [l;F;T;unary TSort a]))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N l Z)).
Definition construct_scoped (SQ:derives G (fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) Context [n;Db])) : derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db (Succ d)
 (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T)).
Proof.
 exact (construct_covered G N L C P Q h V D m Cb n Db d k E l F r Z A T a av MN MP MQ
 (ArithmeticSupportedPrefixCapacity.selected _ Cs Rs Ns h V D p)
 (ArithmeticSupportedPrefixCapacity.selected _ Ct Rt Nt h V D q)
 DH EC FC UD SB NB CB WP HP TA NA NV TT HW NE SQ).
Defined.
Definition construct : derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db (Succ d)
 (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T)).
Proof. exact (construct_scoped (ArithmeticTypingOffsetCarrier.wf_scope G Q n Db MQ WQ)). Defined.
End Declarations.
End ArithmeticBinderPrefixesConstruction.
Print Assumptions ArithmeticBinderPrefixesConstruction.construct.
Print Assumptions ArithmeticBinderPrefixesConstruction.construct_scoped.

Print Assumptions ArithmeticBinderPrefixesConstruction.construct_covered.
