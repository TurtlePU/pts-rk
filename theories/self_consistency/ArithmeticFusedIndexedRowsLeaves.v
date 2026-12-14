(** Read the original variable's own declaration before specializing a
    slot. Both the value and its classifier are the actual compact outputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticModelCarrier ArithmeticTypingOffsetSetup
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedPrepaidRowsLeaves ArithmeticFusedPrepaidRowsDispatch ArithmeticFusedFutureLeaves
 ArithmeticFusedIndexedRows ArithmeticFusedIndexedRowsUse ArithmeticFusedIndexedWindow ArithmeticTypedEnvironmentSyntax.
Module ArithmeticFusedIndexedRowsLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedIndexedRows.ArithmeticFusedIndexedRows.
Module U:=ArithmeticFusedIndexedRowsUse.ArithmeticFusedIndexedRowsUse.
Module D:=ArithmeticFusedPrepaidRowsDispatch.ArithmeticFusedPrepaidRowsDispatch.
Local Abbreviation rn:=rename_term.
Local Abbreviation number O a i:=(ArithmeticCheckerFacts.fact (K.syntax_table O) (Succ (K.syntax_bound O)) Natural [a;i]).
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation get:=ArithmeticTypedEnvironmentSyntax.get.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Definition sort G O p k C e d a i
 (m:derives G (K.conditions (R.worker p))) (target:derives G (ArithmeticTypingOffsetSetup.conditions (R.core p)))
 (num:derives G (ArithmeticCheckerFacts.fact (R.Q.src_original (R.core p)) (Succ (R.Q.src_bound (R.core p))) Natural [a;i])):
 derives G (spec O p k C e d (unary TSort a) (unary TSort (nc 0))).
Proof.
 apply U.introduce;intros H f move h n D0 E u B depth reserve span state env slots subj class typed0.
 rewrite !ArithmeticArgumentPruning.unary_rename in subj,class.
 pose proof (move _ m) as mm;rewrite K.conditions_rename in mm.
 pose proof (move _ target) as tt;rewrite ArithmeticTypingOffsetSetup.conditions_rename in tt.
 pose proof (move _ num) as nn;rewrite ArithmeticCheckerFacts.fact_rename in nn.
 exact (ArithmeticFusedPrepaidRowsLeaves.sort_at _ (R.map (rn f) p) (rn f e)
  (Add (rn f (R.initial p)) (rn f d)) (rn f a) (rn f i) n D0 E u B mm tt nn subj class typed0).
Defined.
Definition variable G O p k C e d a A i
 (read_value:forall H f,mv G H f->forall n E u,derives H (run (K.rename_parameters f (R.worker p)) Zero n E (unary TVar (rn f a)) u)->
 derives H (get (K.rename_parameters f (R.worker p)) E (rn f i) u))
 (idx:derives G (Le (Succ i) k)) (lk:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i A)):
 derives G (spec O p k C e d (unary TVar a) A).
Proof.
 apply U.introduce;intros H f move h n D0 E u B depth reserve span state env slots subj class typed0.
 rewrite ArithmeticArgumentPruning.unary_rename in subj.
 pose proof (move _ lk) as old;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in old.
 pose (O':=K.rename_parameters f O);pose (p':=R.map (rn f) p).
 eapply (ArithmeticFusedIndexedWindow.shrink _ (R.core p') (R.root p') (R.price p') (rn f e) h
  (R.seed p') (Add (R.initial p') (rn f d)) (top O' p')).
 - exact (ArithmeticFusedIndexedWindow.window _ _ _ _ _ depth reserve).
 - apply ArithmeticAdditionOrder.right_monotone,depth.
 - eapply (X.use H O' (R.worker p') (R.world p' h) (R.seed p') (top O' p') (rn f k) (rn f C)
    n D0 E (rn f i) (rn f A) u B);[exact slots|exact (move _ idx)|exact old|exact (read_value H f move n E u subj)|exact class].
Defined.
End ArithmeticFusedIndexedRowsLeaves.
Print Assumptions ArithmeticFusedIndexedRowsLeaves.variable.
