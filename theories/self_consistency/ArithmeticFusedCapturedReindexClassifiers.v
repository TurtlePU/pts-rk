(** A unit insertion advances the stored size index of every captured
    declaration classifier. The original supported environment supplies
    the old worker row for the same source declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticWorkerConstructionOperations ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturality
 ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax ArithmeticFusedRankOneReplaySyntax
 ArithmeticFusedClosureClassifiers ArithmeticFusedClosureBudget ArithmeticFusedClosureEnvironment
 ArithmeticFusedAtomicAppendBudget.
Module ArithmeticFusedCapturedReindexClassifiers.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module N:=ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module T:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module A:=ArithmeticFusedClosureClassifiers.ArithmeticFusedClosureClassifiers.
Local Abbreviation K:=C.source.
Local Abbreviation tr:=C.transport.
Local Abbreviation rn:=rename_term.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Local Abbreviation b:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation get:=ArithmeticTypedEnvironmentSyntax.lookup.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation env:=ArithmeticFusedClosureEnvironment.enveloped.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].
Definition data O W P R m q k C0 n D E c F:=And (C.conditions W)
 (And (env O P R (K W) m q k C0 n D E) (And (Le c n) (T.mapped (tr W) c E F))).
Lemma data_ren O W P R m q k C0 n D E c F f:rename_formula f (data O W P R m q k C0 n D E c F)=
 data (N.rename_parameters f O) (C.rename_parameters f W) (Q.rename_parameters f P) (Q.rename_parameters f R)
 (rn f m) (rn f q) (rn f k) (rn f C0) (rn f n) (rn f D) (rn f E) (rn f c) (rn f F).
Proof. unfold data;cbn [rename_formula];rewrite C.conditions_rename,ArithmeticFusedClosureEnvironment.enveloped_ren,T.mapped_rename;reflexivity. Qed.

Definition value G O W P R m q k C0 n D E c F (h:derives G (data O W P R m q k C0 n D E c F))
 i A0 v y (bi:derives G (Le (Succ i) k)) (lk:derives G (get O C0 i A0))
 (old:derives G (run (K W) Zero n E A0 v)) (now:derives G (run (K W) Zero (Succ n) F A0 y)):
 derives G (stored (val m) (Succ q) y).
Proof.
 pose proof (and_left _ _ _ h) as hw.
 pose proof (C.transport_conditions _ _ hw) as ht.
 pose proof (ArithmeticHereditaryNaturality.mapped_replace G (tr W) Zero n E A0 v c F y ht ltac:(field h) ltac:(field h)
   (ArithmeticWorkerConstructionOperations.export_source G W ArithmeticHereditaryProgram.Replace [Zero;n;E;A0;v] hw old)
   (ArithmeticWorkerConstructionOperations.export_source G W ArithmeticHereditaryProgram.Replace [Zero;Succ n;F;A0;y] hw now)) as shifted.
 eapply (ArithmeticFusedClosureBudget.term_shift G (T.completion_bound (tr W)) (T.completion_table (tr W)) (val m) q c v y);
   [exact (T.completion_model _ _ ht)|exact shifted|].
 exact (A.use G O (K W) m q k C0 n E i A0 v (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ h))) bi lk old).
Defined.
Definition row G O W P R m q k C0 n D E c F (h:derives G (data O W P R m q k C0 n D E c F))
 i A0 y (bi:derives G (Le (Succ i) k)) (lk:derives G (get O C0 i A0))
 (now:derives G (run (K W) Zero (Succ n) F A0 y)):derives G (stored (val m) (Succ q) y).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ h)) as origin.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ origin))) as en.
 pose proof (ArithmeticSupportedEnvironmentSyntax.use_entries G O P R (K W) (b m) Zero k C0 n D Zero k C0 n D E i A0
     (and_right _ _ _ (and_right _ _ _ en)) bi lk) as found.
 pose proof (push 2 (b m) G _ h) as hh;unfold raise in hh;rewrite data_ren in hh.
 pose proof (push 2 (b m) G _ bi) as ii.
 pose proof (push 2 (b m) G _ lk) as ll;unfold raise in ll;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in ll.
 pose proof (push 2 (b m) G _ now) as yy;unfold raise in yy;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in yy.
 eapply (eliminate 2 (b m));[|exact found];unfold raise;rewrite ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren.
 eapply (value _ (N.up_parameters 2 O) (C.up_parameters 2 W) (Q.up_parameters 2 P) (Q.up_parameters 2 R)
  (up 2 m) (up 2 q) (up 2 k) (up 2 C0) (up 2 n) (up 2 D) (up 2 E) (up 2 c) (up 2 F) (under _ _ _ hh)
  (up 2 i) (up 2 A0) (Var 0));[apply under;exact ii|apply under;exact ll|eapply and_left;eapply and_right;apply here|apply under;exact yy].
Defined.
Definition all G O W P R m q k C0 n D E c F (worker:derives G (C.conditions W))
 (origin:derives G (env O P R (K W) m q k C0 n D E)) (cut:derives G (Le c n))
 (map0:derives G (T.mapped (tr W) c E F)):derives G (A.all O (K W) m (Succ q) k C0 (Succ n) F).
Proof.
 assert (h:derives G (data O W P R m q k C0 n D E c F))
  by (apply and_intro;[exact worker|apply and_intro;[exact origin|apply and_intro;assumption]]).
 pose proof (push 3 (A.box O (K W)) G _ h) as hh;unfold raise in hh;rewrite data_ren in hh.
 apply introduce,imp_intro,imp_intro,imp_intro.
 eapply (row _ (N.up_parameters 3 O) (C.up_parameters 3 W) (Q.up_parameters 3 P) (Q.up_parameters 3 R)
  (up 3 m) (up 3 q) (up 3 k) (up 3 C0) (up 3 n) (up 3 D) (up 3 E) (up 3 c) (up 3 F));
  [do 3 apply under;exact hh|do 2 apply under;apply here|apply under,here|apply here].
Defined.
End ArithmeticFusedCapturedReindexClassifiers.
Print Assumptions ArithmeticFusedCapturedReindexClassifiers.all.
