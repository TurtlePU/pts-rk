(** Use each original typing premise to initialize the common occurrence and binder witness. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticNormalReadIdentity ArithmeticBinaryConstructors ArithmeticFusedZeroHead ArithmeticMaximumFunctionality
 ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticRankStampRequest ArithmeticRankStampInduction
 ArithmeticRankStampChildren ArithmeticRankStampTransport ArithmeticRankStampCombine ArithmeticFactTransport ArithmeticSelectedStampInduction ArithmeticSelectedStampWitness ArithmeticSelectedStampJoins ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticArgumentPruning ArithmeticSelectedStampTyping ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkInduction ArithmeticFusedSelectedTypedMarkJoin ArithmeticFusedSelectedTypedMarkRules ArithmeticFusedSelectedTypedMarkTable ArithmeticOriginalApplicationOccurrences ArithmeticSuperdevelopmentSubstitutionInduction.

Module ArithmeticFusedSelectedTypedMarkTyping.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankStampWitness.ArithmeticRankStampWitness ArithmeticRankStampRequest.ArithmeticRankStampRequest
 ArithmeticRankStampInduction.ArithmeticRankStampInduction ArithmeticRankStampChildren.ArithmeticRankStampChildren ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMarkInduction.ArithmeticFusedSelectedTypedMarkInduction ArithmeticSelectedStampLeaves.ArithmeticSelectedStampLeaves ArithmeticFusedSelectedTypedMarkWitness.ArithmeticFusedSelectedTypedMarkWitness.
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation App:=(binary TApp).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Local Abbreviation width:=ArithmeticRankStampWitness.width.
Definition top G X Z k n D t a (IH:derives G (prior X Z k)) (LT:derives G (Le (Succ t) k))
 (N:derives G (normal (obs X) n t)) (TY:derives G (typing (obs X) n D t (Sort a))):derives G (output X Z n D t (Sort a) Zero).
Proof. destruct (top_input G (obs X) n D t a N TY) as [bounds proof];exact (child _ X Z k t (fields n D (Sort a) Zero Zero Zero a Zero Zero Zero) IH LT bounds proof). Defined.
Definition classified G X Z k n D t T a i (IH:derives G (prior X Z k)) (LT:derives G (Le (Succ t) k))
 (N:derives G (normal (obs X) n t)) (TY:derives G (typing (obs X) n D t T)) (S:derives G (sorted (obs X) n D T a i)):derives G (output X Z n D t T i).
Proof. destruct (classified_input G (obs X) n D t T a i N TY S) as [bounds proof];exact (child _ X Z k t (fields n D T i Zero Zero a Zero Zero Zero) IH LT bounds proof). Defined.
Definition function G X Z k n D t A B a i b j g (IH:derives G (prior X Z k)) (LT:derives G (Le (Succ t) k))
 (N:derives G (normal (obs X) n t)) (TY:derives G (typing (obs X) n D t (Pi A B))) (L:derives G (sorted (obs X) n D A a i))
 (R:derives G (sorted (obs X) (Succ n) (Ext D A) B b j)) (M:derives G (view (Succ i) j g)):derives G (output X Z n D t (Pi A B) g).
Proof. destruct (function_input G (obs X) n D t A B a i b j g N TY L R M) as [bounds proof];exact (child _ X Z k t (fields n D (Pi A B) g A B a i b j) IH LT bounds proof). Defined.
Local Abbreviation model:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation marked:=ArithmeticFusedSelectedTypedMarkWitness.output.
Local Abbreviation join:=ArithmeticFusedSelectedTypedMarkJoin.binder.
Local Abbreviation asking:=ArithmeticSelectedStampTyping.asking.
Local Abbreviation rn:=rename_term.
Definition context_type G P n D U x t T (E:derives G(Eq x U))(H:derives G(typing P n(Ext D U)t T)):derives G(typing P n(Ext D x)t T).
Proof. eapply ArithmeticFactTransport.transport;[|exact H];repeat first[split|apply eq_reflexivity|exact tt|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply symmetry;exact E]]. Qed.
Definition leaf G X Z (bit:bool)n D c T g (M:derives G(model X Z))(TY:derives G(typing(obs X)n D(unary(if bit then TVar else TSort)c)T))
 (old:derives G(ArithmeticSelectedStampWitness.output X n D(unary(if bit then TVar else TSort)c)g)):
 derives G(marked X Z n D(unary(if bit then TVar else TSort)c)T g).
Proof.
 eapply ArithmeticSelectedStampWitness.open_output;[exact old|];intros K f mv0 l h pp;rewrite output_ren,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticArgumentPruning.unary_rename in pp.
 eapply close;apply and_intro;[exact pp|eapply ArithmeticFusedSelectedTypedMarkRules.leaf].
 - pose proof(mv0 _ M)as m;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in m;exact m.
 - pose proof(mv0 _ TY)as t;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in t;exact t.
 - exact pp.
Qed.
Definition product G X S1 Z k n D x y U d a b c av g s (M:derives G (ready X)) (S0:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (graph:derives G(model X Z))(IH:derives G (prior X Z k)) (SK:derives G (Eq (Pi x y) k)) (N:derives G (normal (obs X) n (Pi x y)))
 (TY:derives G (typing (obs X) n D (Pi x y) (Sort c))) (A:derives G (typing (obs X) n D x (Sort a)))
 (B:derives G (typing (obs X) (Succ n) (Ext D U) y (Sort b))) (AV:derives G (number (obs X) a av))
 (RD:derives G (read (obs X) n x d U)) (Q:derives G (asking (obs X) n D (Sort c) g s)):derives G (output X Z n D (Pi x y) (Sort c) g).
Proof.
 pose proof (and_left _ _ _ M) as mm;pose proof (ArithmeticFusedZeroHead.first _ (obs X) PiNode _ _ _ mm N) as nx.
 pose proof (ArithmeticNormalReadIdentity.readback_identity _ true _ _ _ _ _ _ _ _ (normal_model _ _ mm) nx RD) as eu.
 assert (TU:derives G (typing (obs X) n D U (Sort a))) by (eapply ArithmeticFactTransport.transport;[|exact A];repeat split;first [apply eq_reflexivity|exact eu|exact tt]).
 eapply transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply at_sort;[exact mm|exact Q]|].
 pose(bd:=context_type _ _ _ _ _ _ _ _ eu B).
 eapply(join G X S1 Z false n D x y (Sort b)(Sort c)a av Zero Zero Zero);[exact M|exact S0|exact graph|exact TY|exact nx|
  apply and_intro;[exact A|exact AV]|exact bd|exact(num_width _ _ _ _ 1 AV)|apply zero| | |apply eq_reflexivity|apply eq_reflexivity].
 - eapply top;[exact IH|eapply right_equality;[exact SK|apply first_bound]|exact nx|exact A].
 - eapply top;[exact IH|eapply right_equality;[exact SK|apply second_bound]|exact(ArithmeticFusedZeroHead.second _ (obs X) PiNode _ _ _ mm N)|exact bd].
Qed.
Definition lambda G X S1 Z k n D x y U V d a av b bv g s (M:derives G (ready X)) (S0:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (graph:derives G(model X Z))(IH:derives G (prior X Z k)) (SK:derives G (Eq (Lam x y) k)) (N:derives G (normal (obs X) n (Lam x y)))
 (TY:derives G (typing (obs X) n D (Lam x y) (Pi U V))) (A:derives G (typing (obs X) n D x (Sort a))) (RD:derives G (read (obs X) n x d U))
 (U0:derives G (sorted (obs X) n D U a av)) (V0:derives G (sorted (obs X) (Succ n) (Ext D U) V b bv))
 (Y:derives G (typing (obs X) (Succ n) (Ext D U) y V)) (BG:derives G (Le g (width (obs X))))
 (Q:derives G (asking (obs X) n D (Pi U V) g s)):derives G (output X Z n D (Lam x y) (Pi U V) g).
Proof.
 pose proof (and_left _ _ _ M) as mm.
 pose proof (ArithmeticFusedZeroHead.first _ (obs X) LamNode _ _ _ mm N) as NX.
 pose proof (ArithmeticNormalReadIdentity.readback_identity _ true _ _ _ _ _ _ _ _ (normal_model G (obs X) mm) NX RD) as EU.
 pose proof (at_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm (normal_eq G (obs X) n x U EU NX) U0 V0 Q) as BD.
 pose(bd:=context_type _ _ _ _ _ _ _ _ EU Y).
 assert(v:derives G(sorted(obs X)(Succ n)(Ext D x)V b bv))by(apply and_intro;[exact(context_type _ _ _ _ _ _ _ _ EU(and_left _ _ _ V0))|eapply and_right;exact V0]).
 eapply(join G X S1 Z true n D x y V(Pi U V)a av g bv b);[exact M|exact S0|exact graph|exact TY|exact NX|
  apply and_intro;[exact A|eapply and_right;exact U0]|exact bd|exact(num_width _ _ _ _ 1(and_right _ _ _ U0))|exact BG| | |exact BD|apply and_intro;[apply binary_equal;[apply symmetry;exact EU|apply eq_reflexivity]|exact v]].
 - eapply top;[exact IH|eapply right_equality;[exact SK|apply first_bound]|exact NX|exact A].
 - eapply classified;[exact IH|eapply right_equality;[exact SK|apply second_bound]|exact(ArithmeticFusedZeroHead.second _ (obs X) LamNode _ _ _ mm N)|exact bd|exact v].
Qed.
Theorem application G X S1 Z k n D x y T g s (M:derives G(ready X))(F:derives G(ArithmeticSelectedDeclarationHead.inputs S1(prefixes X)(obs X)))
 (graph:derives G(model X Z))(IH:derives G(prior X Z k))(SK:derives G(Eq(App x y)k))(N:derives G(normal(obs X)n(App x y)))
 (TY:derives G(typing(obs X)n D(App x y)T))(Q:derives G(asking(obs X)n D T g s)):derives G(marked X Z n D(App x y)T g).
Proof.
 eapply(ArithmeticOriginalApplicationOccurrences.original G X S1 n D x y T _ M F N TY).
 intros K f o mv0 O;rewrite output_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv0 _ M)as m;rewrite ArithmeticSelectedStampLeaves.ready_ren in m;pose(Y:=ren f X);pose(P:=obs Y).
 pose proof(mv0 _ graph)as tab;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in tab.
 pose proof(mv0 _ IH)as ih;rewrite prior_ren in ih;pose proof(mv0 _ SK)as sk;cbn [rename_formula]in sk;rewrite ArithmeticBinaryConstructors.binary_rename in sk.
 pose proof(mv0 _ Q)as rq;unfold asking,ArithmeticSelectedStampTyping.asking in rq;rewrite request_rename in rq.
 pose(hd:=and_left _ _ _ O);pose(old:=and_left _ _ _ (and_right _ _ _ O));pose(mm:=and_left _ _ _ m).
 pose(nf:=and_left _ _ _ hd);pose(L:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ hd)));pose(R:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hd)))).
 pose(prices:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hd)))).
 assert(nt:derives K(normal P(rn f n)(rn f T)))by(eapply and_left;do 5 eapply and_right;exact old).
 assert(st:derives K(sorted P(rn f n)(rn f D)(rn f T)(o 4)(o 5)))by(apply and_intro;[eapply and_left;do 4 eapply and_right;exact old|do 10 eapply and_right;exact old]).
 eapply transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply at_sorted;[exact mm|exact nt|exact st|exact rq]|].
 eapply(ArithmeticFusedSelectedTypedMarkJoin.application K Y(rn f Z)(rn f n)(rn f D)(rn f x)(rn f y)(rn f T)o m tab O).
 - eapply function;[exact ih|eapply right_equality;[exact sk|apply first_bound]|exact(ArithmeticFusedZeroHead.first _ P AppNode _ _ _ mm nf)|exact L|eapply and_left;exact prices|eapply and_right;exact prices|eapply and_left;do 2 eapply and_right;exact O].
 - eapply classified;[exact ih|eapply right_equality;[exact sk|apply second_bound]|exact(ArithmeticFusedZeroHead.second _ P AppNode _ _ _ mm nf)|exact R|eapply and_left;exact prices].
Qed.
End ArithmeticFusedSelectedTypedMarkTyping.
Print Assumptions ArithmeticFusedSelectedTypedMarkTyping.application.
Print Assumptions ArithmeticFusedSelectedTypedMarkTyping.lambda.
