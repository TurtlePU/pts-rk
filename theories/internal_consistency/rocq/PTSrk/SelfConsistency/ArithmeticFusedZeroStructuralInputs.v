(** Exact genuine recursive judgments for the three normalized typing
    clauses, after identifying a normal binder annotation with its readback. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameRules
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNormalReadIdentity ArithmeticJointApplicationAssembly ArithmeticFusedZeroHead ArithmeticTypingNormality.
Module ArithmeticFusedZeroStructuralInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions.ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Inductive rule:=Product|Abstraction|Application.
(** k,C,A,B, body/function, argument, result classifier, a,av,b,bv,c,cv,
    normalized argument and its ReadN proof, raw substitution and its ReadN proof. *)
Definition subject (r:rule) (p:nat->term):=match r with Product=>binary TPi (p 2) (p 3)|Abstraction=>binary TLam (p 2) (p 4)|Application=>binary TApp (p 4) (p 5) end.
Definition classifier (r:rule) (p:nat->term):=match r with Product=>unary TSort (p 11)|Abstraction=>binary TPi (p 2) (p 3)|Application=>p 6 end.
Definition pmap f (p:nat->term):=fun i=>rename_term f (p i).
Lemma subject_ren r p f:rename_term f (subject r p)=subject r (pmap f p).
Proof. destruct r;apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma classifier_ren r p f:rename_term f (classifier r p)=classifier r (pmap f p).
Proof. destruct r;first [apply ArithmeticBinaryConstructors.binary_rename|apply ArithmeticArgumentPruning.unary_rename|reflexivity]. Qed.
Definition bctx (p:nat->term):=binary GExtend (p 1) (p 2).
Lemma bctx_ren p f:rename_term f (bctx p)=bctx (pmap f p).
Proof. apply ArithmeticBinaryConstructors.binary_rename. Qed.
Inductive source_fact:=
 | ParentType | ParentNormal | DomainType | RangeType | DomainGrade | RangeGrade | DomainIH | RangeIH
 | FormGrade | FormMaximum | BodyType | BodyIH | FunctionType | FunctionIH | ArgumentIH | ComputedIH | ReadArgument | RawSubstitution | ReadComputed | ComputedNormal.
Definition input F r (p:nat->term) i:=match i with
 | ParentType=>typing (origin F) (p 0) (p 1) (subject r p) (classifier r p)
 | ParentNormal=>ArithmeticHereditaryNormalSyntax.normal (terminal F) (p 0) (subject r p)
 | DomainType=>typing (origin F) (p 0) (p 1) (p 2) (unary TSort (p 7))
 | RangeType=>typing (origin F) (Succ (p 0)) (bctx p) (p 3) (unary TSort (p 9))
 | DomainGrade=>ArithmeticFusedZeroTypedApplication.grade (origin F) (p 7) (p 8)
 | RangeGrade=>ArithmeticFusedZeroTypedApplication.grade (origin F) (p 9) (p 10)
 | DomainIH=>spec F (p 0) (p 1) (p 2) (unary TSort (p 7))
 | RangeIH=>spec F (Succ (p 0)) (bctx p) (p 3) (unary TSort (p 9))
 | FormGrade=>match r with Product=>ArithmeticFusedZeroTypedApplication.grade (origin F) (p 11) (p 12)|_=>Eq Zero Zero end
 | FormMaximum=>match r with Product=>fact (syntax_table (origin F)) (Succ (syntax_bound (origin F))) Maximum [Succ (p 8);p 10;p 12]|_=>Eq Zero Zero end
 | BodyType=>match r with Abstraction=>typing (origin F) (Succ (p 0)) (bctx p) (p 4) (p 3)|_=>Eq Zero Zero end
 | BodyIH=>match r with Abstraction=>spec F (Succ (p 0)) (bctx p) (p 4) (p 3)|_=>Eq Zero Zero end
 | FunctionType=>match r with Application=>typing (origin F) (p 0) (p 1) (p 4) (binary TPi (p 2) (p 3))|_=>Eq Zero Zero end
 | FunctionIH=>match r with Application=>spec F (p 0) (p 1) (p 4) (binary TPi (p 2) (p 3))|_=>Eq Zero Zero end
 | ArgumentIH=>match r with Application=>spec F (p 0) (p 1) (p 5) (p 2)|_=>Eq Zero Zero end
 | ComputedIH=>match r with Application=>spec F (p 0) (p 1) (p 6) (unary TSort (p 9))|_=>Eq Zero Zero end
 | ReadArgument=>match r with Application=>ArithmeticFusedZeroTypedApplication.read (origin F) (p 0) (p 5) (p 14) (p 13)|_=>Eq Zero Zero end
 | RawSubstitution=>match r with Application=>fact (syntax_table (origin F)) (Succ (syntax_bound (origin F))) Substitute [Zero;p 13;p 3;p 15]|_=>Eq Zero Zero end
 | ReadComputed=>match r with Application=>ArithmeticFusedZeroTypedApplication.read (origin F) (p 0) (p 15) (p 16) (p 6)|_=>Eq Zero Zero end
 | ComputedNormal=>match r with Application=>ArithmeticHereditaryNormalSyntax.normal (origin F) (p 0) (p 6)|_=>Eq Zero Zero end
end.

Lemma input_rename F r p i f:rename_formula f (input F r p i)=input (rename_family f F) r (pmap f p) i.
Proof. destruct i;cbn [input];try destruct r;cbn [input];unfold ArithmeticFusedZeroTypedApplication.grade,ArithmeticFusedZeroTypedApplication.read;
 repeat first [rewrite typing_rename|rewrite ArithmeticHereditaryNormalSyntax.normal_rename|rewrite spec_ren|rewrite ArithmeticNormalizedFacts.fact_rename|
 rewrite fact_rename|rewrite subject_ren|rewrite classifier_ren|rewrite bctx_ren|rewrite ArithmeticArgumentPruning.unary_rename|
 rewrite ArithmeticBinaryConstructors.binary_rename];reflexivity. Qed.
Record context G F v r p:Type:=Context {
 fixed:ready G F; supply:ArithmeticFusedZeroFrameProvider.provider G F;
 container:derives G (Le (ArithmeticFusedZeroFrameBounds.data F) (box F));
 small:forall i,i<15->derives G (Le (v i) (box F)); frame:derives G (state F v (p 0) (p 1));
 source:forall i,derives G (input F r p i)}.
Arguments fixed {G F v r p} _ _.
Arguments supply {G F v r p} _.
Arguments container {G F v r p} _.
Arguments small {G F v r p} _ _ _.
Arguments frame {G F v r p} _.
Arguments source {G F v r p} _ _.
Definition lifted_context G K f (m:move G K f) F v r p (C:context G F v r p):context K (rename_family f F) (pmap f v) r (pmap f p).
Proof. constructor.
 - exact (ready_at _ _ _ m F (fixed C)).
 - exact (ArithmeticFusedZeroFrameProvider.next G K f m F (supply C)).
 - pose proof (m _ (container C)) as H;cbn [rename_formula] in H;rewrite ArithmeticFusedZeroFrameLeaves.data_rename in H;exact H.
 - intros i Hi;exact (m _ (small C i Hi)).
 - pose proof (m _ (frame C)) as H;rewrite state_ren in H;exact H.
 - intro i;rewrite <-input_rename;exact (m _ (source C i)).
Defined.
Definition normal_classifier G F t k C A (M:ready G F) (H:derives G (typing (origin F) k C t A)):
 derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k A).
Proof. exact (ArithmeticTypingNormality.type_normal G _ _ _ _ _ _ _ _ k C t A (M old_scope) (M old_normal)
 (original_model _ _ (M origin_model)) (original_model _ _ (M terminal_model)) (normal_model _ _ (M origin_model)) (normal_model _ _ (M terminal_model)) H). Defined.
Definition annotation G F v r p (C:context G F v r p):derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) (p 0) (p 2)).
Proof. destruct r.
 - exact (ArithmeticFusedZeroHead.first _ _ ArithmeticBinaryConstructors.PiNode _ _ _ (fixed C terminal_model) (source C ParentNormal)).
 - exact (ArithmeticFusedZeroHead.first _ _ ArithmeticBinaryConstructors.LamNode _ _ _ (fixed C terminal_model) (source C ParentNormal)).
 - exact (ArithmeticFusedZeroHead.first _ _ ArithmeticBinaryConstructors.PiNode _ _ _ (fixed C terminal_model)
 (normal_classifier _ _ _ _ _ _ (fixed C) (source C FunctionType))).
Defined.
Definition range G F v r p (C:context G F v r p):derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) (Succ (p 0)) (p 3)).
Proof. destruct r.
 - exact (ArithmeticFusedZeroHead.second _ _ ArithmeticBinaryConstructors.PiNode _ _ _ (fixed C terminal_model) (source C ParentNormal)).
 - exact (ArithmeticFusedZeroHead.second _ _ ArithmeticBinaryConstructors.PiNode _ _ _ (fixed C terminal_model)
 (normal_classifier _ _ _ _ _ _ (fixed C) (source C ParentType))).
 - exact (ArithmeticFusedZeroHead.second _ _ ArithmeticBinaryConstructors.PiNode _ _ _ (fixed C terminal_model)
 (normal_classifier _ _ _ _ _ _ (fixed C) (source C FunctionType))).
Defined.
Definition normal_read G F k t d u (M:ready G F) (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k t))
 (R:derives G (ArithmeticFusedZeroTypedApplication.read (origin F) k t d u)):derives G (Eq t u).
Proof. exact (ArithmeticNormalReadIdentity.readback_identity G true _ _ _ _ k t d u (normal_model _ _ (M terminal_model)) N
 (ArithmeticJointApplicationAssembly.normal_fact G (origin F) (terminal F) ArithmeticNormalizedProgram.ReadN [k;t;d;u] (M origin_model) (M terminal_model)
 (M source_syntax) (M source_normal) R)). Defined.
Definition goal F v r p:=result F (p 0) (p 1) (subject r p) (classifier r p) (v 12) (v 13) (v 14).
Lemma goal_rename F v r p f:rename_formula f (goal F v r p)=goal (rename_family f F) (pmap f v) r (pmap f p).
Proof. unfold goal;rewrite result_ren,subject_ren,classifier_ren;reflexivity. Qed.
End ArithmeticFusedZeroStructuralInputs.
Print Assumptions ArithmeticFusedZeroStructuralInputs.lifted_context.
Print Assumptions ArithmeticFusedZeroStructuralInputs.range.
