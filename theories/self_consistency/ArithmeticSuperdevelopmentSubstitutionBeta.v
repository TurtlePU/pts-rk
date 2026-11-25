(** Transport the computed-head beta rule through an original substitution.
    Inverting the substituted lambda produces its body and lift. The original
    interchange construction supplies the beta equation for the new redex. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticSubstitutionNodeView ArithmeticSubstitutionInterchangeConstruction ArithmeticSubstitutionInterchangeModelBounds ArithmeticModelCarrier ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation check:=ArithmeticCheckerFacts.model.
Local Abbreviation external:=ArithmeticSubstitutionInterchangeModelBounds.output.
Local Abbreviation subst R C k u t v :=(fact R (Succ C) Substitute [k;u;t;v]).
Local Abbreviation scoped R C n t :=(fact R (Succ C) Scope [n;t]).
Local Abbreviation slide R C k t v :=(fact R (Succ C) Shift [k;t;v]).
Local Abbreviation graph:=ArithmeticSuperdevelopment.model.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation App:=(binary TApp).
Definition original G C R W T n k arg z s b out body image lift
 (M:derives G (check C R (Succ C))) (N:derives G (check W T (Succ W))) (cap:derives G (Le (external C) W)) (ck:derives G (Le k n))
 (B:derives G (scoped R C (Succ (Succ n)) b)) (A:derives G (scoped R C (Succ n) arg)) (U:derives G (scoped R C n z))
 (S0:derives G (subst R C Zero arg b s)) (Y:derives G (subst R C k z s out)) (L:derives G (slide R C Zero z lift))
 (F:derives G (subst R C (Succ k) lift b body)) (D:derives G (subst R C k z arg image)):
 derives G (subst T W Zero image body out).
Proof.
 pose proof (ArithmeticSubstitutionInterchangeConstruction.construct G C R n Zero k arg z lift b s out body image M (ArithmeticOrderDeductions.zero G k) ck B A U S0 Y L F D) as h.
 pose proof (renaming _ _ S N) as nn;rewrite model_rename in nn;pose proof (renaming _ _ S cap) as cc;cbn [rename_formula] in cc;rewrite ArithmeticSubstitutionInterchangeModelBounds.output_rename in cc.
 eapply ex_elim;[exact h|];unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 eapply (ArithmeticModelCarrier.original_fact _ (external (shift_term C)) (shift_term W) (Var 0) (shift_term T));[apply under;exact cc| |apply under;exact nn|].
 all: unfold shift_term;rewrite <-ArithmeticSubstitutionInterchangeModelBounds.output_rename;first [eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition open_node G mode C R k u a b y Z (M:derives G (check C R (Succ C))) (O:derives G (subst R C k u (binary (tag mode) a b) y))
 (go:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall x v s,
 derives K (ArithmeticSubstitutionNodeView.point mode (rename_term f R) (Succ (rename_term f C)) (rename_term f k) (rename_term f u) (rename_term f a) (rename_term f b) (rename_term f y) x v s)->derives K (rename_formula f Z)):derives G Z.
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G mode C R k u a b y M O) as h.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3 C);[|exact h];unfold raise;
 eapply (go _ (fun j=>3+j) (ArithmeticFusedZeroFrameWitnesses.raised 3 C G _) (Var 2) (Var 1) (Var 0));apply here.
Defined.
Record calculation G C R W T V H n k arg z s ann b out head image f u:Type:=Data {
 source:derives G (check C R (Succ C));target:derives G (check W T (Succ W));size:derives G (Le (external C) W);
 model:derives G (graph V T (Succ W) H);cutoff:derives G (Le k n);
 body_scope:derives G (scoped R C (Succ (Succ n)) b);argument_scope:derives G (scoped R C (Succ n) arg);substituent_scope:derives G (scoped R C n z);
 contractum:derives G (subst R C Zero arg b s);output:derives G (subst R C k z s out);
 lambda_image:derives G (subst R C k z (Lam ann b) head);argument_image:derives G (subst R C k z arg image);
 function_child:derives G (reach V H n f head);argument_child:derives G (reach V H n u image);
 room:derives G (Le (query n (App f u) out) V)}.
Arguments source {G C R W T V H n k arg z s ann b out head image f u} _.
Arguments lambda_image {G C R W T V H n k arg z s ann b out head image f u} _.
Definition lift G C R W T V H n k arg z s ann b out head image f u K g (m:ArithmeticFusedZeroFrameWitnesses.move G K g)
 (P:calculation G C R W T V H n k arg z s ann b out head image f u):
 calculation K (rename_term g C) (rename_term g R) (rename_term g W) (rename_term g T) (rename_term g V) (rename_term g H) (rename_term g n)
 (rename_term g k) (rename_term g arg) (rename_term g z) (rename_term g s) (rename_term g ann) (rename_term g b) (rename_term g out) (rename_term g head)
 (rename_term g image) (rename_term g f) (rename_term g u).
Proof.
 destruct P as [M N B S0 J d a z0 c y l x f0 u0 q];constructor.
 - pose proof (m _ M) as e;rewrite model_rename in e;exact e.
 - pose proof (m _ N) as e;rewrite model_rename in e;exact e.
 - pose proof (m _ B) as e;cbn [rename_formula] in e;rewrite ArithmeticSubstitutionInterchangeModelBounds.output_rename in e;exact e.
 - pose proof (m _ S0) as e;rewrite ArithmeticSuperdevelopment.model_rename in e;exact e.
 - exact (m _ J).
 - pose proof (m _ d) as e;rewrite fact_rename in e;exact e.
 - pose proof (m _ a) as e;rewrite fact_rename in e;exact e.
 - pose proof (m _ z0) as e;rewrite fact_rename in e;exact e.
 - pose proof (m _ c) as e;rewrite fact_rename in e;exact e.
 - pose proof (m _ y) as e;rewrite fact_rename in e;exact e.
 - pose proof (m _ l) as e;rewrite fact_rename in e;cbn [map] in e;rewrite binary_rename in e;exact e.
 - pose proof (m _ x) as e;rewrite fact_rename in e;exact e.
 - pose proof (m _ f0) as e;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in e;exact e.
 - pose proof (m _ u0) as e;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in e;exact e.
 - pose proof (m _ q) as e;cbn [rename_formula] in e;unfold ArithmeticWorkerBodyParallelProgram.query in e;rewrite ArithmeticCallSyntax.invoke_rename in e;cbn [map] in e;rewrite binary_rename in e;exact e.
Defined.
Definition from_fields G C R W T V H n k arg z s ann b out head image f u a body shifted
 (P:calculation G C R W T V H n k arg z s ann b out head image f u)
 (X:derives G (ArithmeticSubstitutionNodeView.point LamNode R (Succ C) k z ann b head a body shifted)):derives G (reach V H n (App f u) out).
Proof.
 destruct P as [M N B S0 J d a0 z0 c y l x f0 u0 q].
 eapply (ArithmeticSuperdevelopment.beta G V T (Succ W) H n f u a body image out);[exact S0| |exact u0| |exact q].
 - eapply ArithmeticFactTransport.transport;[|exact f0];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;exact X|exact tt]]].
 - eapply (original G C R W T n k arg z s b out body image shifted);[exact M|exact N|exact B|exact J|exact d|exact a0|exact z0|exact c|exact y|eapply and_left;eapply and_right;exact X|eapply and_right;eapply and_right;eapply and_right;exact X|exact x].
Defined.
Theorem beta G C R W T V H n k arg z s ann b out head image f u
 (P:calculation G C R W T V H n k arg z s ann b out head image f u):derives G (reach V H n (App f u) out).
Proof.
 eapply (open_node G LamNode C R k z ann b head);[exact (source P)|exact (lambda_image P)|].
 intros K g m a body shifted X;unfold ArithmeticWorkerBodyParallelProgram.pass;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
 eapply from_fields;[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K g m P)|exact X].
Qed.
End ArithmeticSuperdevelopmentSubstitutionBeta.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionBeta.original.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionBeta.beta.
