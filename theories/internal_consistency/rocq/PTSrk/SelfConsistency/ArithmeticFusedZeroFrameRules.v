(** Assemble each positive-arity normalized typing rule in the same
    terminal worker, over the actual source and lifted destination frames. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameLift
 ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroBinderClosure ArithmeticFusedZeroApplicationClosure ArithmeticFusedZeroApplicationRoom
 ArithmeticJointApplicationAssembly ArithmeticJointStructuralCases ArithmeticTypingNormality ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticFusedZeroFrameRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Definition here_point F v k C t A u V:=ArithmeticFusedZeroTypedApplication.point (classes F) (terminal F) (destination F) Zero k C (v 12) (v 13) (v 14) t A u V.
Definition source G F op xs (M:ready G F) (H:derives G (fact (syntax_table (origin F)) (Succ (syntax_bound (origin F))) op xs)):
 derives G (fact (syntax_table (terminal F)) (Succ (syntax_bound (terminal F))) op xs).
Proof. exact (ArithmeticJointStructuralCases.original_fact G (origin F) (terminal F) op xs (M origin_model) (M terminal_model) (M source_syntax) H). Defined.
Definition target G F op xs (M:ready G F) (H:derives G (fact (syntax_table (origin F)) (Succ (syntax_bound (origin F))) op xs)):
 derives G (fact (syntax_table (destination F)) (Succ (syntax_bound (destination F))) op xs).
Proof. exact (ArithmeticJointStructuralCases.original_fact G (terminal F) (destination F) op xs (M terminal_model) (M destination_model) (M terminal_syntax)
 (source G F op xs M H)). Defined.
Section Rules.
Variables (G:list formula) (F:family) (v z:nat->term) (k C A B X AX Z BZ a av b bv:term).
Let n:=v 12. Let D:=v 13. Let E:=v 14. Let Y:=z 12.
Let u:=ArithmeticFusedZeroFrameLift.child z n D X.
Let Actx:=binary GExtend C A.
Hypothesis M:ready G F.
Hypothesis cur:derives G (state F v k C).
Hypothesis ext:derives G (ArithmeticFusedZeroFrameLift.at_child F z k C A n D E X).
Hypothesis TA:derives G (typing (origin F) k C A (unary TSort a)).
Hypothesis TB:derives G (typing (origin F) (Succ k) Actx B (unary TSort b)).
Hypothesis NA:derives G (ArithmeticFusedZeroTypedApplication.grade (origin F) a av).
Hypothesis NB:derives G (ArithmeticFusedZeroTypedApplication.grade (origin F) b bv).
Hypothesis PA:derives G (here_point F v k C A (unary TSort a) X AX).
Hypothesis PB:derives G (here_point F u (Succ k) Actx B (unary TSort b) Z BZ).
Let child:=and_left _ _ _ ext.
Let mn:=M terminal_model. Let mq:=M destination_model.
Let local:=scope_data G F v k C cur.
Let lifted:=scope_data G F u (Succ k) Actx child.
Let pre:=terminal_environment G F v k C cur mn (terminal_cover _ _ _ _ _ M cur).
Let post:=terminal_environment G F u (Succ k) Actx child mn (terminal_cover _ _ _ _ _ M child).
Let dsmall:=target_context_bound G F v k C cur.
Let SH:=and_right _ _ _ ext.
Let qa:=target G F Natural [a;av] M NA. Let qb:=target G F Natural [b;bv] M NB.
Local Ltac bind_guards:=
 first [exact mn|exact mq|exact (M terminal_syntax)|exact (M terminal_normal)|exact (M source_width)|
 exact local|exact lifted|exact dsmall|exact (M output_syntax)|exact (M output_worker)|exact (M binder_worker)|exact (M binder_typing)|
 exact (M quote_syntax)|exact (M quote_normal)|exact (and_left _ _ _ pre)|exact (and_right _ _ _ pre)|exact SH|exact (and_left _ _ _ post)|
 exact TA|exact TB|exact qa|exact qb|exact PA|exact PB].
Definition product c cv
 (T:derives G (typing (origin F) k C (binary TPi A B) (unary TSort c)))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k (binary TPi A B)))
 (NC:derives G (ArithmeticFusedZeroTypedApplication.grade (origin F) c cv))
 (MX:derives G (fact (syntax_table (origin F)) (Succ (syntax_bound (origin F))) Maximum [Succ av;bv;cv])):
 derives G (result F k C (binary TPi A B) (unary TSort c) n D E).
Proof.
 assert (out:derives G (And (here_point F v k C (binary TPi A B) (unary TSort c) (binary TPi X Z) (unary TSort c))
 (And (Le (binary TPi X Z) (width F)) (Le (unary TSort c) (width F))))).
 { eapply (ArithmeticFusedZeroBinderClosure.product_in G (origin F) (classes F) (terminal F) (destination F)
 (raw F) (data F) k C n D E Y A B a av b bv X AX Z BZ);first [bind_guards|exact T|exact N|
 exact (source G F Natural [c;cv] M NC)|exact (target G F Maximum [Succ av;bv;cv] M MX)]. }
 exact (ArithmeticJointApplicationAssembly.result_of_point G _ _ _ _ _ Zero k C n D E _ _ _ _
 (and_left _ _ _ (and_right _ _ _ out)) (and_right _ _ _ (and_right _ _ _ out)) (and_left _ _ _ out)).
Defined.
Definition abstraction t U K (T:derives G (typing (origin F) k C (binary TLam A t) (binary TPi A B)))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k (binary TLam A t)))
 (St:derives G (typing (origin F) (Succ k) Actx t B)) (Pt:derives G (here_point F u (Succ k) Actx t B U K)):
 derives G (result F k C (binary TLam A t) (binary TPi A B) n D E).
Proof.
 pose proof (ArithmeticTypingNormality.type_normal G _ _ _ _ _ _ _ _ k C (binary TLam A t) (binary TPi A B) (M old_scope) (M old_normal)
 (original_model _ _ (M origin_model)) (original_model _ _ mn) (normal_model _ _ (M origin_model)) (normal_model _ _ mn) T) as classifier.
 assert (out:derives G (And (here_point F v k C (binary TLam A t) (binary TPi A B) (binary TLam X U) (binary TPi X Z))
 (And (Le (binary TLam X U) (width F)) (Le (binary TPi X Z) (width F))))).
 { eapply (ArithmeticFusedZeroBinderClosure.abstraction_in G (origin F) (classes F) (terminal F) (destination F)
 (raw F) (data F) k C n D E Y A B a av b bv X AX Z BZ);first [bind_guards|exact T|exact N|exact classifier|exact St|exact Pt]. }
 exact (ArithmeticJointApplicationAssembly.result_of_point G _ _ _ _ _ Zero k C n D E _ _ _ _
 (and_left _ _ _ (and_right _ _ _ out)) (and_right _ _ _ (and_right _ _ _ out)) (and_left _ _ _ out)).
Defined.
Definition application f t Ct s c du ut fn Ft arg Targ V Vt
 (T:derives G (typing (origin F) k C (binary TApp f t) Ct))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k (binary TApp f t)))
 (TF:derives G (typing (origin F) k C f (binary TPi A B)))
 (RU:derives G (ArithmeticFusedZeroTypedApplication.read (origin F) k t du ut))
 (SUB:derives G (fact (syntax_table (origin F)) (Succ (syntax_bound (origin F))) Substitute [Zero;ut;B;s]))
 (RC:derives G (ArithmeticFusedZeroTypedApplication.read (origin F) k s c Ct))
 (NC:derives G (ArithmeticHereditaryNormalSyntax.normal (origin F) k Ct))
 (PF:derives G (here_point F v k C f (binary TPi A B) fn Ft))
 (PT:derives G (here_point F v k C t A arg Targ)) (PC:derives G (here_point F v k C Ct (unary TSort b) V Vt)):
 derives G (result F k C (binary TApp f t) Ct n D E).
Proof.
 pose proof (ArithmeticFusedZeroBinderClosure.source_field _ _ _ _ _ _ 2 _ T (M source_width)) as small.
 pose proof (ArithmeticFusedZeroApplicationClosure.construct_in G (origin F) (classes F) (destination F) (terminal F) (destination F)
 k C n D E Y f t A B Ct s c du ut a av b bv X AX Z BZ fn Ft arg Targ V Vt (raw F) (data F)
 (M origin_model) mn mq (M source_syntax) (M source_normal) (M terminal_syntax) (M terminal_normal)
 (M old_scope) (M old_normal) N TF TA TB NA NB RU SUB RC (and_right _ _ _ pre) (and_left _ _ _ pre) SH (and_left _ _ _ post)
 PA PB PF PT PC NC (M source_width) small local lifted dsmall (M output_syntax) (M output_worker) (M app_worker) (M app_typing)
 (M comparison_syntax) (M comparison_normal) (M quote_syntax) (M quote_normal) (M class_model) mq (M class_syntax) (M class_normal)
 (M terminal_syntax) (M terminal_normal)) as out.
 exact (ArithmeticJointApplicationAssembly.result_of_point G _ _ _ _ _ Zero k C n D E _ _ _ _
 (and_left _ _ _ (and_right _ _ _ out)) (and_right _ _ _ (and_right _ _ _ out)) (and_left _ _ _ out)).
Defined.
End Rules.
End ArithmeticFusedZeroFrameRules.
Print Assumptions ArithmeticFusedZeroFrameRules.product.
Print Assumptions ArithmeticFusedZeroFrameRules.abstraction.
Print Assumptions ArithmeticFusedZeroFrameRules.application.
