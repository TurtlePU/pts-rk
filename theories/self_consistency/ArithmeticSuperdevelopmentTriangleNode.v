(** Comparison at an application left uncontracted by the optional pass.
    The greedy head may be rigid or may have become a lambda. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCallArguments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWorkerBodyParallelProgram ArithmeticPositiveMonotonicity ArithmeticFiniteSetActions ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticSuperdevelopment ArithmeticSuperdevelopmentPass ArithmeticFusedZeroFrameWitnesses ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticSuperdevelopmentBinder ArithmeticParallelPassEffect.
Module ArithmeticSuperdevelopmentTriangleNode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation model:=ArithmeticSuperdevelopment.model.
Local Abbreviation included:=ArithmeticPositiveMonotonicity.included.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition output G W D n t u v (E:derives G (Eq u v)) (P:derives G (pass W D n t u)):derives G (pass W D n t v).
Proof. eapply ArithmeticFactTransport.transport;[|exact P];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact E|exact tt]]]. Defined.
Definition output_room G W n t u v (E:derives G (Eq u v)) (B:derives G (Le (query n t u) W)):derives G (Le (query n t v) W).
Proof. eapply left_equality;[eapply (ArithmeticFactTransport.call_equal G Context [n;t;u] [n;t;v]);split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact E|exact tt]]]|exact B]. Defined.
Definition original G p R m b u v (C:derives G (Le (Succ (p 2)) m)) (I:derives G (included (p 1) R (Succ (p 2))))
 (S:derives G (contracted p b u v)):derives G (fact R m Substitute [Zero;u;b;v]).
Proof. apply and_intro;[eapply transitive;[eapply and_left;exact S|exact C]|eapply ArithmeticPositiveMonotonicity.use_included;[exact I|eapply and_left;exact S|eapply and_right;exact S]]. Defined.
Lemma query_rename n t u f:rename_term f (query n t u)=query (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma room_rename n t u W f:rename_formula f (Le (query n t u) W)=Le (query (rename_term f n) (rename_term f t) (rename_term f u)) (rename_term f W).
Proof. cbn [rename_formula];rewrite query_rename;reflexivity. Qed.
Definition open_beta G p F U v Z (H:derives G (beta p F U v))
 (go:forall K f,move G K f->forall a b,derives K (Eq (rename_term f F) (binary TLam a b))->
 derives K (contracted (ren f p) b (rename_term f U) (rename_term f v))->derives K (rename_formula f Z)):derives G Z.
Proof. eapply eliminate;[|exact H];unfold raise;eapply (go _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 (radius p) G _) (Var 1) (Var 0));[eapply and_left|eapply and_right];apply here. Defined.
Definition contracted_application G p R m W D n f u F U v (M:derives G (model W R m D))
 (C:derives G (Le (Succ (p 2)) m)) (I:derives G (included (p 1) R (Succ (p 2))))
 (E:derives G (beta p F U v)) (L:derives G (pass W D n f F)) (A:derives G (pass W D n u U))
 (B:derives G (Le (query n (binary TApp f u) v) W)):derives G (pass W D n (binary TApp f u) v).
Proof.
 eapply open_beta;[exact E|];intros K g mv a b HH HS.
 pose proof (mv _ M) as MM;rewrite ArithmeticSuperdevelopment.model_rename in MM.
 pose proof (mv _ C) as CC;pose proof (mv _ I) as IM;rewrite ArithmeticPositiveMonotonicity.included_rename in IM.
 pose proof (mv _ L) as LL;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in LL.
 pose proof (mv _ A) as AA;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in AA.
 pose proof (mv _ B) as BB;rewrite room_rename,binary_rename in BB.
 rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,binary_rename.
 eapply ArithmeticSuperdevelopment.beta;[exact MM|exact (output _ _ _ _ _ _ _ HH LL)|exact AA|exact (original K (ren g p) _ _ _ _ _ CC IM HS)|exact BB].
Defined.
Theorem application G p R m W D n f u F U v (M:derives G (model W R m D))
 (C:derives G (Le (Succ (p 2)) m)) (I:derives G (included (p 1) R (Succ (p 2))))
 (E:derives G (effect p F U v)) (L:derives G (pass W D n f F)) (A:derives G (pass W D n u U))
 (B:derives G (Le (query n (binary TApp f u) v) W)):derives G (pass W D n (binary TApp f u) v).
Proof.
 eapply or_elim;[exact E| |eapply contracted_application;[apply under;exact M|apply under;exact C|apply under;exact I|apply here|apply under;exact L|apply under;exact A|apply under;exact B]].
 eapply output;[apply symmetry;eapply and_right;apply here|].
 eapply ArithmeticSuperdevelopment.application;[apply under;exact M|apply under;exact L|apply under;exact A|].
 eapply output_room;[eapply and_right;apply here|apply under;exact B].
Qed.
End ArithmeticSuperdevelopmentTriangleNode.
Print Assumptions ArithmeticSuperdevelopmentTriangleNode.application.
