(** The framed finite-table induction reads the variable index of the
    original declaration, and retains the same grade for its sort rules. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticArgumentPruning ArithmeticNormalizedProgram ArithmeticModelCarrier ArithmeticTypedEnvironmentSyntax ArithmeticTypingLeafSteps ArithmeticTypingOffsetSetup
 ArithmeticFusedFutureLeaves ArithmeticFusedFutureEntry ArithmeticFusedPrepaidRowsLeaves ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameWitnesses ArithmeticFusedIndexedSlotsVariable
 ArithmeticFusedIndexedWindow ArithmeticFusedFramedRows ArithmeticFusedFramedRowsUse ArithmeticFusedFramedRowsFamily
 ArithmeticFusedStagedDispatch ArithmeticFusedTerminalSourceRestart.
Module ArithmeticFusedFramedRowsDispatch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Module P:=ArithmeticFusedFramedRowsFamily.ArithmeticFusedFramedRowsFamily.
Module U:=ArithmeticFusedFramedRowsUse.ArithmeticFusedFramedRowsUse.
Module M:=ArithmeticFusedStagedDispatch.ArithmeticFusedStagedDispatch.
Module Z:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation number H a i:=(ArithmeticCheckerFacts.fact (B.K.syntax_table H) (Succ (B.K.syntax_bound H)) Natural [a;i]).
Definition pointwise G F0 p k C e d t A
 (prove:forall H f,mv G H f->forall n D E h u V, derives H (point (F.rename_family f F0) (R.map (rn f) p)
 (rn f k) (rn f C) (rn f e) (rn f d) (rn f t) (rn f A) n D E h u V)):
 derives G (spec F0 p k C e d t A).
Proof.
 apply U.fields;intros H f mf v _ _ _;apply U.actual;intros J z mz h u V.
 rewrite ArithmeticFusedZeroFrameProvider.compose_family,R.map_comp,!ArithmeticEquality.rename_term_comp.
 assert (same:R.map (fun t=>rn z (rn f t)) p=R.map (rn (fun i=>z (f i))) p)
 by (apply R.map_ext;intro x;apply ArithmeticEquality.rename_term_comp).
 rewrite same;eapply prove;exact (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ mf mz).
Defined.
Record ready G PF (data:P.payload):=Ready {
 origin_ok:R.F.origin PF=F.origin (fst data);
 source:Z.ready G (fst data);
 offsets:derives G (ArithmeticTypingOffsetSetup.conditions (R.core (snd data)));
 old:derives G (Le (B.K.syntax_bound (F.origin (fst data))) (B.K.syntax_bound (F.terminal (fst data))));
 small:derives G (Le (B.K.syntax_bound (F.origin (fst data))) (R.Q.src_bound (R.core (snd data))));
 size:B.K.normal_bound (F.destination (fst data))=R.Q.out_aux_bound (R.core (snd data));
 table:B.K.normal_table (F.destination (fst data))=R.Q.out_aux (R.core (snd data)) }.
Definition carry G H f PF p (go:mv G H f) (r:ready G PF p):ready H (R.F.ren f PF) (P.map (rn f) p).
Proof. destruct r as [eq src mq old0 fit sz tab];constructor.
 - change (B.K.rename_parameters f (R.F.origin PF)=B.K.rename_parameters f (F.origin (fst p)));rewrite eq;reflexivity.
 - exact (ArithmeticFusedZeroFrameWitnesses.ready_at G H f go _ src).
 - pose proof (go _ mq) as m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m;exact m.
 - exact (go _ old0).
 - exact (go _ fit).
 - change (rn f (B.K.normal_bound (F.destination (fst p)))=rn f (R.Q.out_aux_bound (R.core (snd p))));rewrite sz;reflexivity.
 - change (rn f (B.K.normal_table (F.destination (fst p)))=rn f (R.Q.out_aux (R.core (snd p))));rewrite tab;reflexivity.
Defined.
Definition orig G PF p (r:ready G PF p):derives G (B.K.conditions (R.F.origin PF)).
Proof. rewrite (origin_ok _ _ _ r);exact (source _ _ _ r Z.origin_model). Defined.
Definition variable G F0 p k C e d a A i (mk:derives G (B.K.conditions (F.terminal F0)))
 (num:derives G (number (F.terminal F0) a i)) (idx:derives G (Le (Succ i) k))
 (lk:derives G (ArithmeticTypedEnvironmentSyntax.lookup (F.origin F0) C i A)):
 derives G (spec F0 p k C e d (unary TVar a) A).
Proof.
 apply pointwise;intros H f go n D E h u V.
 rewrite ArithmeticArgumentPruning.unary_rename. pose (p':=R.map (rn f) p).
 pose proof (go _ mk) as m;rewrite B.K.conditions_rename in m.
 pose proof (go _ num) as nu;rewrite ArithmeticCheckerFacts.fact_rename in nu.
 pose proof (go _ lk) as lo;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in lo.
 unfold point;do 8 apply imp_intro.
 eapply (ArithmeticFusedIndexedWindow.shrink _ (R.core p') (R.root p') (R.price p') (rn f e) h (R.seed p')
 (Add (R.initial p') (rn f d)) (B.top (F.origin (F.rename_family f F0)) p'));[| |].
 - eapply ArithmeticFusedIndexedWindow.window;[do 7 apply under;apply here|do 6 apply under;apply here].
 - apply ArithmeticAdditionOrder.right_monotone;do 7 apply under;apply here.
 - eapply (B.X.use _ _ (F.terminal (F.rename_family f F0)) (R.world p' h) (R.seed p') _ (rn f k) (rn f C) n D E (rn f i) (rn f A) u V);
   [do 3 apply under;apply here|do 8 apply under;exact (go _ idx)|do 8 apply under;exact lo|
   eapply ArithmeticFusedIndexedSlotsVariable.get_row;[do 8 apply under;exact m|do 8 apply under;exact nu|do 2 apply under;apply here]|
   apply under,here].
Defined.
Definition sort G PF data k C e d a i (r:ready G PF data)
 (num:derives G (ArithmeticCheckerFacts.fact (R.Q.src_original (R.core (snd data))) (Succ (R.Q.src_bound (R.core (snd data)))) Natural [a;i])):
 derives G (spec (fst data) (snd data) k C e d (unary TSort a) (unary TSort (nc 0))).
Proof.
 apply pointwise;intros H f go n D E h u V.
 rewrite !ArithmeticArgumentPruning.unary_rename.
 pose proof (carry G H f PF data go r) as r0.
 pose (F0:=F.rename_family f (fst data));pose (p:=R.map (rn f) (snd data)).
 pose (q:=R.Parameters (F.terminal F0) (R.core p) (R.root p) (R.price p) (R.seed p) (R.initial p)).
 pose proof (go _ num) as nu;rewrite ArithmeticCheckerFacts.fact_rename in nu.
 unfold point;do 8 apply imp_intro.
 eapply (ArithmeticFusedPrepaidRowsLeaves.sort_at _ q (rn f e) (Add (R.initial p) (rn f d)) (rn f a) (rn f i) n D E u V);
 [do 8 apply under;exact (source _ _ _ r0 Z.terminal_model)|do 8 apply under;exact (offsets _ _ _ r0)|
 do 8 apply under;exact nu|do 2 apply under;apply here|apply under,here|].
 match goal with |-derives ?J _=>change (derives J (ArithmeticCheckerFacts.fact (R.Q.out_aux (R.core p)) (Succ (R.Q.out_aux_bound (R.core p)))
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;u;V])) end.
 assert (tb:B.K.normal_table (F.destination F0)=R.Q.out_aux (R.core p)) by exact (table _ _ _ r0).
 assert (sz:B.K.normal_bound (F.destination F0)=R.Q.out_aux_bound (R.core p)) by exact (size _ _ _ r0).
 rewrite <-tb,<-sz;apply here.
Defined.
Definition leaf G PF data d k C kind a B0 (r:ready G PF data)
 (old0:derives G (ty (R.F.origin PF) k C (unary (ArithmeticTypingLeafSteps.tag kind) a) B0)):
 derives G (spec (fst data) (snd data) k C (R.F.reach PF) d (unary (ArithmeticTypingLeafSteps.tag kind) a) B0).
Proof.
 rewrite (origin_ok _ _ _ r) in old0.
 destruct kind.
 - eapply (ArithmeticFusedFutureLeaves.read G true (F.origin (fst data)) k C a B0);[exact (source _ _ _ r Z.origin_model)|exact old0|].
   intros J f go i num info;rewrite spec_ren,ArithmeticArgumentPruning.unary_rename.
   pose proof (carry G J f PF data go r) as r0.
   eapply (variable _ _ _ _ _ _ _ _ _ i);[exact (source _ _ _ r0 Z.terminal_model)| |exact (and_right _ _ _ info)|exact (and_left _ _ _ info)].
   eapply ArithmeticModelCarrier.original_fact;[exact (old _ _ _ r0)|exact (B.K.original_model _ _ (source _ _ _ r0 Z.origin_model))|
    exact (B.K.original_model _ _ (source _ _ _ r0 Z.terminal_model))|exact num].
 - eapply (ArithmeticFusedFutureLeaves.read G false (F.origin (fst data)) k C a B0);[exact (source _ _ _ r Z.origin_model)|exact old0|].
   intros J f go i num info;rewrite spec_ren,ArithmeticArgumentPruning.unary_rename.
   pose (data':=P.map (rn f) data);pose (PF':=R.F.ren f PF);pose proof (carry G J f PF data go r) as r0.
   eapply (R.I.equal_A P.schema J (P.Family (R.F.origin PF') data' (R.F.reach PF') (rn f d))
      (rn f k) (rn f C) (unary TSort (rn f a)) (unary TSort (nc 0)));[exact info|].
   eapply (sort _ PF' data' _ _ _ _ _ i r0);eapply ArithmeticModelCarrier.original_fact;[exact (small _ _ _ r0)|
    exact (B.K.original_model _ _ (source _ _ _ r0 Z.origin_model))|apply ArithmeticTypingOffsetSetup.source_original,(offsets _ _ _ r0)|exact num].
Defined.
Definition methods:M.source_methods P.observation.
Proof. refine (M.SourceMethods P.observation ready orig carry _ leaf).
 intros G PF data e r;destruct r;constructor;assumption. Defined.
Definition critical G PF data e:=M.Source.critical P.observation methods G PF data Zero (R.budget (R.F.origin PF) e).
Definition typed G PF data e k C t A0 (r:ready G PF data) (cases:critical G PF data e)
 (t0:derives G (ty (R.F.origin PF) k C t A0)):derives G (spec (fst data) (snd data) k C e Zero t A0).
Proof. eapply (M.Source.original_typing P.observation methods G PF data Zero (R.budget (R.F.origin PF) e) e);
 [exact r|exact cases|exact t0|apply ArithmeticFusedTerminalSourceRestart.unit_credit]. Defined.
End ArithmeticFusedFramedRowsDispatch.
Print Assumptions ArithmeticFusedFramedRowsDispatch.variable.
Print Assumptions ArithmeticFusedFramedRowsDispatch.typed.
