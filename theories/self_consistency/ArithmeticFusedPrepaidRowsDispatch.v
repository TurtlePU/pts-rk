(** Only three normalized typing clauses are structural. Source readiness
    for a remembered row consists of its original model and the fixed
    compact and offset models used to observe its two leaves. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning
 ArithmeticModelCarrier ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureLeaves ArithmeticTypingLeafSteps
 ArithmeticTypingOffsetSetup ArithmeticFusedFutureEntry ArithmeticFusedInsertionPaths ArithmeticFusedPrepaidRows ArithmeticFusedPrepaidRowsLeaves ArithmeticFusedStagedDispatch ArithmeticFusedCapturedMemory ArithmeticFusedTerminalSourceRestart.
Module ArithmeticFusedPrepaidRowsDispatch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFusedPrepaidRows.ArithmeticFusedPrepaidRows.
Local Abbreviation rn:=rename_term.
Local Abbreviation unary:=ArithmeticCheckerProgram.unary.
Local Abbreviation tag:=ArithmeticTypingLeafSteps.tag.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation move G J f:=(forall X,derives G X->derives J (rename_formula f X)).
Record ready (G:list formula) (P:F.family) (p:parameters):=Ready {
 original_model:derives G (K.conditions (F.origin P));
 compact_model:derives G (K.conditions (worker p));
 offsets:derives G (ArithmeticTypingOffsetSetup.conditions (core p));
 original_syntax:derives G (Le (K.syntax_bound (F.origin P)) (Q.src_bound (core p))) }.
Definition carry G J f P p (mv:move G J f) (r:ready G P p):ready J (F.ren f P) (map (rn f) p).
Proof.
 destruct r as [model compact target fits];constructor.
 - pose proof (mv _ model) as h;rewrite K.conditions_rename in h;exact h.
 - pose proof (mv _ compact) as h;rewrite K.conditions_rename in h;exact h.
 - pose proof (mv _ target) as h;rewrite ArithmeticTypingOffsetSetup.conditions_rename in h;exact h.
 - exact (mv _ fits).
Defined.
Definition leaf G P p d k C kind a A (r:ready G P p)
 (old:derives G (ty (F.origin P) k C (unary (tag kind) a) A)):
 derives G (spec p (F.reach P) (Add (initial p) d) (unary (tag kind) a) A).
Proof.
 destruct kind.
 - eapply ArithmeticFusedPrepaidRowsLeaves.variable;exact (compact_model _ _ _ r).
 - eapply (ArithmeticFusedFutureLeaves.read G false (F.origin P) k C a A);[exact (original_model _ _ _ r)|exact old|].
   intros J f mv i number result. rewrite spec_ren,ArithmeticArgumentPruning.unary_rename.
   pose (P':=F.ren f P);pose (p':=map (rn f) p);pose proof (carry G J f P p mv r) as child.
   eapply (I.equal_A schema J (Family (F.origin P') p' (F.reach P') (rn f d)) (rn f k) (rn f C)
      (unary TSort (rn f a)) (unary TSort (ArithmeticCheckerProgram.nc 0))).
   + exact result.
   + eapply (ArithmeticFusedPrepaidRowsLeaves.sort_spec _ _ _ _ _ i);[exact (compact_model _ _ _ child)|exact (offsets _ _ _ child)|].
     eapply ArithmeticModelCarrier.original_fact;[exact (original_syntax _ _ _ child)|
       exact (K.original_model _ _ (original_model _ _ _ child))|apply ArithmeticTypingOffsetSetup.source_original, (offsets _ _ _ child)|exact number].
Defined.
Module D:=ArithmeticFusedStagedDispatch.ArithmeticFusedStagedDispatch.
Definition methods:D.source_methods observation.
Proof.
 refine (D.SourceMethods observation ready original_model carry _ leaf).
 intros G P p e r;destruct r;constructor;assumption.
Defined.
Definition critical G P p b:=D.Source.critical observation methods G P p Zero b.
Definition typed G P p e k C t A (models:ready G P p)
 (rules:critical G P p (budget (F.origin P) e)) (original:derives G (ty (F.origin P) k C t A)):
 derives G (spec p e (initial p) t A).
Proof.
 eapply change_grade;[apply arithmetic,addition_zero|].
 eapply (D.Source.original_typing observation methods G P p Zero (budget (F.origin P) e) e k C t A);
 [exact models|exact rules|exact original|apply ArithmeticFusedTerminalSourceRestart.unit_credit].
Defined.
Definition restart G O P p m q tick k C E t A b r n D0 u V0 PS QS e
 (models:ready G (remembered O P) p) (rules:critical G (remembered O P) p (budget O e))
 (old:derives G (ty O k C t A))
 (env:derives G (C.slots (worker p) (ArithmeticFusedFutureEntry.readout (core p))
    (world p e) (seed p) (initial p) n D0 E))
 (actual:derives G (ArithmeticFusedCapturedMemory.answer_point O (worker p) (ArithmeticFusedFutureEntry.readout (core p))
   PS QS m q tick k C n D0 E t A b r u V0)):
 derives G (V.validity (world p e) (seed p) (initial p) (ArithmeticFusedInsertionPaths.node Zero n D0 u V0)).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ actual))) as result.
 eapply (ArithmeticFusedPrepaidRowsLeaves.use _ p e (initial p) t A n D0 E);
 [exact (typed G (remembered O P) p e k C t A models rules old)|exact env|exact (and_left _ _ _ result)|
  exact (and_left _ _ _ (and_right _ _ _ result))|].
 exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ result))).
Defined.
End ArithmeticFusedPrepaidRowsDispatch.
Print Assumptions ArithmeticFusedPrepaidRowsDispatch.leaf.
Print Assumptions ArithmeticFusedPrepaidRowsDispatch.restart.
