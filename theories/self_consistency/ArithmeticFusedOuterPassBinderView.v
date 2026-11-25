(** The hereditary binder view exposes both actual worker rows and the
    environment shift used by the body, at the original rank. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTreeCodes ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryInversion
 ArithmeticHereditaryFunctionBinder ArithmeticFusedZeroFrameWitnesses ArithmeticParallelPassNodeView.
Module ArithmeticFusedOuterPassBinderView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation wr:=ArithmeticTypedEnvironmentSyntax.replaced.
Definition kind:=ArithmeticParallelPassNodeView.binder_kind.
Definition lift F:=binary GExtend F (unary TVar Zero).
Definition shifted P E F:=ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) EnvShift [E;F].
Definition fields l K r n E a b v x y F:=And (Eq v (binary (tag (kind l)) x y))
 (And (wr K r n E a x) (And (shifted K E F) (wr K r (Succ n) (lift F) b y))).
Lemma cases l:ArithmeticHereditaryInversion.replace_cases (tag (kind l))=[replace_binder (tag (kind l))].
Proof. destruct l;reflexivity. Qed.
Definition open0 G l K r n E a b v goal (mk:derives G (conditions K))
 (w:derives G (wr K r n E (binary (tag (kind l)) a b) v))
 (use:forall J f,mv G J f->forall x y F,derives J (fields l (rename_parameters f K) (rn f r) (rn f n) (rn f E)
 (rn f a) (rn f b) (rn f v) x y F)-> derives J (rename_formula f goal)):derives G goal.
Proof.
 pose (tg:=tag (kind l)). pose (R:=syntax_table K). pose (d:=Succ (syntax_bound K)). pose (H:=worker_table K). pose (B:=worker_bound K).
 pose proof (ArithmeticHereditaryInversion.replace_invert G tg B R d H (Succ B) r n E (ArithmeticTreeCodes.pair_term a b) v (worker_model _ _ mk) w) as choice.
 unfold tg in choice;rewrite cases in choice. eapply ArithmeticRelativeHornCases.run;[|exact choice];split;[|exact tt].
 unfold ArithmeticRelativeHornCases.branch;rewrite ArithmeticHereditaryFunctionBinder.binder_size;unfold raise.
 eapply (use _ (fun i=>8+i) (ArithmeticFusedZeroFrameWitnesses.raised 8 B G _) (Var 5) (Var 6) (Var 7)).
 match goal with |-derives (?F::?J) _=>let C:=constr:(F::J) in let rule:=constr:(replace_binder tg) in
 let local:=constr:([Var 0;Var 1;Var 2;binary tg (Var 3) (Var 4);binary tg (Var 5) (Var 6)]) in
 let target:=constr:([r;n;E;binary tg a b;v]) in let arg:=constr:(ArithmeticRelativeHornArguments.argument C rule R d H (Succ B) (slot Replace) local target) in
 pose proof (arg 0 eq_refl (here J F)) as er;pose proof (arg 1 eq_refl (here J F)) as en;
 pose proof (arg 2 eq_refl (here J F)) as ee;pose proof (arg 3 eq_refl (here J F)) as et;pose proof (arg 4 eq_refl (here J F)) as ev;
 let rec0:=constr:(ArithmeticRelativeHornArguments.recursive_premise C rule R d H (Succ B) (query Replace target)) in
 pose proof (rec0 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here J F)) as domain;
 pose proof (rec0 1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here J F)) as shift0;
 pose proof (rec0 2 (slot Replace) [Var 0;Succ (Var 1);lift (Var 7);Var 4;Var 6] ltac:(cbn;lia) eq_refl (here J F)) as body end.
 rewrite ArithmeticHereditaryFunctionBinder.binder_size in er,en,ee,et,ev,domain,shift0,body;cbn [nth] in er,en,ee,et,ev.
 unfold up in et;rewrite binary_rename in et.
 pose (ea:=binary_first _ _ _ _ _ _ et). pose (eb:=binary_second _ _ _ _ _ _ et).
 unfold fields;apply and_intro;[apply symmetry;exact ev|apply and_intro;[|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|exact domain];repeat first [split|exact er|exact en|exact ee|exact ea|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact shift0];repeat first [split|exact ee|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact body];repeat first [split|exact er|apply successor;exact en|exact eb|apply eq_reflexivity|exact tt].
Defined.
End ArithmeticFusedOuterPassBinderView.
Print Assumptions ArithmeticFusedOuterPassBinderView.open0.
