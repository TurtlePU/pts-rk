(** Original finite-table induction for a fixed standing window. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticModelCarrier ArithmeticTypingOffsetSetup
 ArithmeticHereditaryNormalSetup ArithmeticTypingLeafSteps ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureLeaves
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedStagedDispatch ArithmeticFusedPrepaidRowsDispatch
 ArithmeticFusedTerminalSourceRestart ArithmeticFusedIndexedRows ArithmeticFusedIndexedRowsLeaves ArithmeticFusedIndexedSlotsVariable.
Module ArithmeticFusedIndexedRowsDispatch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedIndexedRows.ArithmeticFusedIndexedRows.
Module A:=ArithmeticFusedPrepaidRowsDispatch.ArithmeticFusedPrepaidRowsDispatch.
Module L0:=ArithmeticFusedIndexedRowsLeaves.ArithmeticFusedIndexedRowsLeaves.
Module M:=ArithmeticFusedStagedDispatch.ArithmeticFusedStagedDispatch.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Record ready G P p:=Ready {
 base:A.ready G P p;
 compact_width:derives G (Le (K.syntax_bound (R.F.origin P)) (K.syntax_bound (R.worker p))) }.
Definition carry G H f P p (move:mv G H f) (r:ready G P p):ready H (R.F.ren f P) (R.map (rn f) p).
Proof. constructor;[exact (A.carry _ _ _ _ _ move (base _ _ _ r))|exact (move _ (compact_width _ _ _ r))]. Defined.

Definition leaf G P p d k C kind a B (r:ready G P p)
 (old:derives G (ty (R.F.origin P) k C (unary (ArithmeticTypingLeafSteps.tag kind) a) B)):
 derives G (spec (R.F.origin P) p k C (R.F.reach P) d (unary (ArithmeticTypingLeafSteps.tag kind) a) B).
Proof.
 destruct kind.
 - eapply (ArithmeticFusedFutureLeaves.read G true (R.F.origin P) k C a B);[exact (A.original_model _ _ _ (base _ _ _ r))|exact old|].
   intros H f move i num info;rewrite spec_ren,ArithmeticArgumentPruning.unary_rename.
   pose proof (carry G H f P p move r) as r0;pose (p':=R.map (rn f) p);pose (P':=R.F.ren f P).
   pose proof (A.compact_model _ _ _ (base _ _ _ r0)) as mm.
   assert (number:derives H (ArithmeticCheckerFacts.fact (K.syntax_table (R.worker p')) (Succ (K.syntax_bound (R.worker p'))) Natural [rn f a;i])).
   { eapply ArithmeticModelCarrier.original_fact;[exact (compact_width _ _ _ r0)|
    exact (K.original_model _ _ (A.original_model _ _ _ (base _ _ _ r0)))|exact (K.original_model _ _ mm)|exact num]. }
   eapply (L0.variable _ _ p' _ _ _ _ _ _ i);[|exact (and_right _ _ _ info)|exact (and_left _ _ _ info)].
   intros J0 z go n E u raw;pose proof (go _ number) as nn;rewrite ArithmeticCheckerFacts.fact_rename in nn.
   pose proof (go _ mm) as m;rewrite K.conditions_rename in m.
   exact (ArithmeticFusedIndexedSlotsVariable.get_row _ (K.rename_parameters z (R.worker p')) Zero n E (rn z (rn f a)) (rn z i) u m nn raw).
 - eapply (ArithmeticFusedFutureLeaves.read G false (R.F.origin P) k C a B);[exact (A.original_model _ _ _ (base _ _ _ r))|exact old|].
   intros H f move i num result;rewrite spec_ren,ArithmeticArgumentPruning.unary_rename.
   pose (p':=R.map (rn f) p);pose (P':=R.F.ren f P);pose proof (base _ _ _ (carry _ _ _ _ _ move r)) as child.
   eapply (R.I.equal_A schema H (R.Family (R.F.origin P') p' (R.F.reach P') (rn f d)) (rn f k) (rn f C)
     (unary TSort (rn f a)) (unary TSort (nc 0)));[exact result|].
   eapply (L0.sort _ _ p' _ _ _ _ _ i);[exact (A.compact_model _ _ _ child)|exact (A.offsets _ _ _ child)|].
   eapply ArithmeticModelCarrier.original_fact;[exact (A.original_syntax _ _ _ child)|
    exact (K.original_model _ _ (A.original_model _ _ _ child))|apply ArithmeticTypingOffsetSetup.source_original,(A.offsets _ _ _ child)|exact num].
Defined.
Definition methods:M.source_methods observation.
Proof.
 refine (M.SourceMethods observation ready (fun G P p r=>A.original_model _ _ _ (base G P p r)) carry _ leaf).
 intros G P p e r;constructor;[destruct (base _ _ _ r);constructor;assumption|exact (compact_width _ _ _ r)].
Defined.
Definition critical G P p e:=M.Source.critical observation methods G P p Zero (R.budget (R.F.origin P) e).
Definition typed G P p e k C t A0 (model:ready G P p) (rules:critical G P p e)
 (old:derives G (ty (R.F.origin P) k C t A0)):derives G (spec (R.F.origin P) p k C e Zero t A0).
Proof. eapply (M.Source.original_typing observation methods G P p Zero (R.budget (R.F.origin P) e) e);
 [exact model|exact rules|exact old|apply ArithmeticFusedTerminalSourceRestart.unit_credit]. Defined.
End ArithmeticFusedIndexedRowsDispatch.
Print Assumptions ArithmeticFusedIndexedRowsDispatch.leaf.
Print Assumptions ArithmeticFusedIndexedRowsDispatch.typed.
