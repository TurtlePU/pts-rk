(** Select a smaller fixed future range in an actual physical frame. The
    literal insertion table is constructed internally; stored original
    image provenance and the physical worker are preserved. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax ArithmeticFiniteSetActions
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureSourceMemory ArithmeticHereditaryNormalSetup.
Module ArithmeticFusedFutureWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Definition narrow v e I:=Frame (tick v) (cost v) (clock v) (source_depth v) (target_depth v) (passed v)
 (arity v) (domain v) (depth v) (context v) (env v) e I (storage v).
Lemma narrow_ren v e I f:move_frame f (narrow v e I)=narrow (move_frame f v) (rename_term f e) (rename_term f I).
Proof. reflexivity. Qed.
Lemma retained ret s v e I:stored_for ret s (narrow v e I)=stored_for ret s v.
Proof. reflexivity. Qed.
Lemma source_memory O s v e I:ArithmeticFusedFutureSourceMemory.memory O s (narrow v e I)=ArithmeticFusedFutureSourceMemory.memory O s v.
Proof. reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Definition started G s v e I (OLD:derives G (start s v)) (SPAN:derives G (Le (Add (passed v) e) (duration s))):
 derives G (start s (narrow v e I)).
Proof. unfold start;cbn [narrow];repeat first [exact SPAN|field OLD|apply and_intro]. Defined.
Definition prefix G s v (OLD:derives G (start s v)):
 derives G (ArithmeticTypingOffsetSetup.conditions (target s)).
Proof.
 pose proof (and_left _ _ _ OLD) as CH.
 exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ CH)))).
Defined.
Definition point s v e I:=And (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (target s) e I))
 (start s (narrow v e I)).
Definition result s v e:=exists_block 1 (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticTypingOffsetParameters.context_bound (target s))))
 (point (move_setup (fun i=>1+i) s) (move_frame (fun i=>1+i) v) (up 1 e) (Var 0)).
Lemma point_ren s v e I f:rename_formula f (point s v e I)=point (move_setup f s) (move_frame f v) (rename_term f e) (rename_term f I).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticTypingOffsetReamount.at_amount_rename,
 target_ren,start_ren,narrow_ren;reflexivity. Qed.
Definition construct G s v e (OLD:derives G (start s v))
 (SPAN:derives G (Le (Add (passed v) e) (duration s))):derives G (result s v e).
Proof.
 pose (L:=ArithmeticFiniteSetActions.capacity (Succ (ArithmeticTypingOffsetParameters.context_bound (target s)))).
 assert (HA:derives G (Le e (ArithmeticTypingOffsetParameters.amount (target s)))).
 { eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact SPAN]. }
 pose proof (push 1 L G _ OLD) as PO;unfold raise in PO;rewrite start_ren in PO.
 pose proof (push 1 L G _ SPAN) as PS.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 1 L);
 [|exact (ArithmeticTypingOffsetReamount.construct G (target s) e (prefix G s v OLD) HA)].
 apply and_intro.
 - rewrite <-target_ren;apply here.
 - exact (started _ (move_setup (fun i=>1+i) s) (move_frame (fun i=>1+i) v) (up 1 e) (Var 0)
 (under _ _ _ PO) (under _ _ _ PS)).
Defined.
End ArithmeticFusedFutureWindow.
Print Assumptions ArithmeticFusedFutureWindow.started.
Print Assumptions ArithmeticFusedFutureWindow.construct.
