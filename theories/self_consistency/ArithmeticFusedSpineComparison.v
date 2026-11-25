(** All shared operations for the sequential/simultaneous comparison. Produce
    the original identity's tail and the shifted actual argument, together
    with the literal double extension's scope in the insertion worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticCallBounds ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticFusedSpineIdentity ArithmeticFusedSpineTyping ArithmeticFusedSpineHead ArithmeticFusedSpineTrace
 ArithmeticFusedSpineDuplicate ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedZeroSelection ArithmeticSupportedLiftResult ArithmeticStructuralCallBounds ArithmeticBinaryConstructors
 ArithmeticShiftEnvelopes ArithmeticShiftTotality ArithmeticShiftOutputSyntax ArithmeticDiscreteOrder.
Module ArithmeticFusedSpineComparison.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation upI:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation upP:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation dims:=ArithmeticFusedRankOneEnvironmentReplay.inputs.
Local Abbreviation lifted:=ArithmeticFusedRankOneEnvironmentReplay.lifted.
Local Abbreviation shifted:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation orig N op xs:=(ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) op xs).
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation common:=ArithmeticFusedSpineTyping.common.
Local Abbreviation id:=ArithmeticFusedSpineIdentity.point.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition wsize n u:=Exp (ArithmeticShiftEnvelopes.exponent n u).
Definition base I m n u:=sum [m;ArithmeticIdentityReplaceSetup.syntax_bound I;wsize n u;fresh].
Definition heads b:=sum [invoke Scope [Succ b;fresh];query EnvScope [Succ b;Succ (Succ b);Ext (Ext b fresh) fresh];
 query EnvShift [Ext b b;Ext b b];query EnvGet [Ext b b;Zero;b];query Replace [Zero;b;Ext b b;fresh;b]].
Definition resources I P N Q m n u:=let b:=base I m n u in And (ArithmeticFusedSpineDuplicate.comparison P N)
 (And (ArithmeticFusedSpineDuplicate.identity_origin I (src P)) (And (ArithmeticFusedSpineDuplicate.identity_origin I N)
 (And (ArithmeticFusedSpineHead.room N (src P) m) (And (conditions Q) (And (Le (ArithmeticFusedSpineTrace.shifted_size Q) (syntax_bound N))
 (And (Le (heads b) (syntax_bound (src P))) (And (Le (heads b) (worker_bound (src P))) (Le (heads b) (worker_bound N))))))))).
Definition input I N Q m k n E F u:=And (dims N m n (Succ k) (Ext E u)) (And (shifted N E F) (And (Le F m)
 (And (orig Q Scope [n;u]) (Le (Succ k) (ArithmeticIdentityReplaceSetup.normal_bound I))))).
Lemma wsize_ren n u g:rename_term g (wsize n u)=wsize (rename_term g n) (rename_term g u).
Proof. unfold wsize;cbn [rename_term];rewrite ArithmeticShiftEnvelopes.exponent_rename;reflexivity. Qed.
Lemma base_ren I m n u g:rename_term g (base I m n u)=base (upI g I) (rename_term g m) (rename_term g n) (rename_term g u).
Proof. unfold base,sum;cbn [fold_right rename_term];rewrite wsize_ren;reflexivity. Qed.
Lemma heads_ren b g:rename_term g (heads b)=heads (rename_term g b).
Proof. unfold heads,sum,query;cbn [fold_right rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma resources_ren I P N Q m n u g:rename_formula g (resources I P N Q m n u)=resources (upI g I) (upP g P) (rename_parameters g N) (rename_parameters g Q)
 (rename_term g m) (rename_term g n) (rename_term g u).
Proof. unfold resources;cbn [rename_formula];rewrite ArithmeticFusedSpineTyping.cmp_ren,!ArithmeticFusedSpineTyping.ident_ren,ArithmeticFusedSpineHead.room_ren,conditions_rename,
 ArithmeticFusedSpineTrace.shifted_size_ren,heads_ren,base_ren;reflexivity. Qed.
Lemma input_ren I N Q m k n E F u g:rename_formula g (input I N Q m k n E F u)=input (upI g I) (rename_parameters g N) (rename_parameters g Q)
 (rename_term g m) (rename_term g k) (rename_term g n) (rename_term g E) (rename_term g F) (rename_term g u).
Proof. unfold input;cbn [rename_formula];rewrite ArithmeticFusedRankOneEnvironmentReplay.inputs_ren,ArithmeticSupportedLiftResult.shifted_rename,
 ArithmeticCheckerFacts.fact_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition relift G N K m n k E F (M:derives G (ArithmeticFusedSpineHead.room N K m)) (D:derives G (dims N m n k E))
 (S:derives G (shifted N E F)):derives G (lifted K n k E F).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite ArithmeticFusedSpineHead.room_ren in PM.
 pose proof (renaming _ _ Datatypes.S D) as PD;rewrite ArithmeticFusedRankOneEnvironmentReplay.inputs_ren in PD.
 pose proof (renaming _ _ Datatypes.S S) as PS;rewrite ArithmeticSupportedLiftResult.shifted_rename in PS.
 pose (b:=ArithmeticFusedRankOneEnvironmentReplay.seed m).
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G b (syntax_table K) (Succ (syntax_bound K)) (Succ b))|].
 unfold shift_formula;rewrite ArithmeticFusedRankOneEnvironmentReplay.lifted_ren.
 eapply (ArithmeticFusedRankOneEnvironmentReplay.lift _ (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S K) (shift_term m) (Var 0));
 [|apply under;exact PD|apply under;exact PS]. do 6 (apply and_intro;[apply under;get PM|]). eapply and_right;apply here.
Defined.
Definition shared G I P N Q m k n J E F u w (R:derives G (resources I P N Q m n u)) (H:derives G (input I N Q m k n E F u))
 (ID:derives G (id I k J)) (BJ:derives G (Le J (ArithmeticIdentityReplaceSetup.syntax_bound I))) (WU:derives G (orig N Shift [Zero;u;w]))
 (BW:derives G (Le w (wsize n u))):derives G (common I P N k n J E F u w).
Proof.
 pose (b:=base I m n u). assert (CP:derives G (ArithmeticFusedSpineDuplicate.comparison P N)) by (get R).
 assert (CR:derives G (ArithmeticFusedSpineHead.room N (src P) m)) by (get R).
 assert (MN:derives G (conditions N)) by (get CP). assert (D:derives G (dims N m n (Succ k) (Ext E u))) by (get H).
 assert (BG:derives G (Le (heads b) (worker_bound N))) by (get R). assert (BS:derives G (Le (heads b) (syntax_bound (src P)))) by (get R).
 assert (BR:derives G (Le (heads b) (worker_bound (src P)))) by (get R).
 assert (MB:derives G (Le m b)) by (unfold b,base;ArithmeticFusedZeroSelection.pick).
 assert (WB:derives G (Le w b)) by (eapply transitive;[exact BW|unfold b,base;ArithmeticFusedZeroSelection.pick]).
 assert (IB:derives G (Le J b)) by (eapply transitive;[exact BJ|unfold b,base;ArithmeticFusedZeroSelection.pick]).
 assert (NB:derives G (Le n b)) by (eapply transitive with (t:=m);[get D|exact MB]).
 assert (KB:derives G (Le k b)) by (eapply transitive with (t:=m);[apply ArithmeticCallBounds.forget_successor;get D|exact MB]).
 assert (VB:derives G (Le (Ext E u) b)) by (eapply transitive with (t:=m);[get D|exact MB]).
 assert (EB:derives G (Le E b)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact VB]).
 assert (UB:derives G (Le u b)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact VB]).
 assert (FB:derives G (Le F b)) by (eapply transitive with (t:=m);[get H|exact MB]).
 assert (GM:derives G (Le (query EnvShift [Ext E u;Ext F w]) (worker_bound N))).
 { eapply transitive with (t:=heads b);[|exact BG]. eapply transitive with (t:=query EnvShift [Ext b b;Ext b b]);[|unfold heads;ArithmeticFusedZeroSelection.pick].
 unfold query,invoke,binary,unary;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 pose proof (ArithmeticHereditaryConstructors.shift_extension _ _ _ _ _ E u F w (worker_model _ _ MN) ltac:(get H) WU GM) as map_ext.
 pose proof (relift G N (src P) m n (Succ k) (Ext E u) (Ext F w) CR D map_ext) as SR.
 unfold common;do 5 (apply and_intro;[first [exact CP|get R|exact ID|get H]|]).
 apply and_intro;[eapply transitive with (t:=invoke Scope [Succ b;fresh]);[|eapply transitive with (t:=heads b);[unfold heads;ArithmeticFusedZeroSelection.pick|exact BS]]|
 apply and_intro;[eapply transitive with (t:=query EnvScope [Succ b;Succ (Succ b);Ext (Ext b fresh) fresh]);[|eapply transitive with (t:=heads b);[unfold heads;ArithmeticFusedZeroSelection.pick|exact BR]]|]].
 - unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone|apply ArithmeticStructuralCallBounds.pair_monotone].
 - unfold query,invoke,binary,unary;repeat first [assumption|apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone|apply ArithmeticStructuralCallBounds.pair_monotone].
 - do 5 (apply and_intro;[first [get SR|get D|get H|exact WU|exact GM]|]). apply and_intro.
   + eapply transitive with (t:=query EnvGet [Ext b b;Zero;b]);[|eapply transitive with (t:=heads b);[unfold heads;ArithmeticFusedZeroSelection.pick|exact BG]].
     unfold query,invoke,binary,unary;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
   + eapply transitive with (t:=query Replace [Zero;b;Ext b b;fresh;b]);[|eapply transitive with (t:=heads b);[unfold heads;ArithmeticFusedZeroSelection.pick|exact BG]].
     unfold query,invoke,binary,unary;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition with_tail I P N k n J E F u:=BEx (wsize n u)
 (common (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S N) (shift_term k) (shift_term n) (shift_term J) (shift_term E) (shift_term F) (shift_term u) (Var 0)).
Definition result I P N k n E F u:=BEx (ArithmeticIdentityReplaceSetup.syntax_bound I) (with_tail (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S N)
 (shift_term k) (shift_term n) (Var 0) (shift_term E) (shift_term F) (shift_term u)).
Definition shift_argument G I P N Q m k n J E F u (R:derives G (resources I P N Q m n u)) (H:derives G (input I N Q m k n E F u))
 (ID:derives G (id I k J)) (BJ:derives G (Le J (ArithmeticIdentityReplaceSetup.syntax_bound I))):derives G (with_tail I P N k n J E F u).
Proof.
 assert (MQ:derives G (conditions Q)) by (get R). assert (CP:derives G (ArithmeticFusedSpineDuplicate.comparison P N)) by (get R). assert (MN:derives G (conditions N)) by (get CP).
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite resources_ren in PR. pose proof (renaming _ _ Datatypes.S H) as PH;rewrite input_ren in PH.
 pose proof (renaming _ _ Datatypes.S ID) as PI;rewrite ArithmeticFusedSpineIdentity.point_ren in PI. pose proof (renaming _ _ Datatypes.S BJ) as PB.
 eapply ex_elim;[exact (ArithmeticShiftTotality.shift_total G (syntax_bound Q) (syntax_table Q) (syntax_bound N) (syntax_table N) n Zero u (original_model _ _ MQ) (original_model _ _ MN) ltac:(get R) (zero G n) ltac:(get H))|].
 unfold with_tail,BEx;apply fresh_exists;apply and_intro;[eapply and_left;apply here|].
 eapply (shared _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S Q) (shift_term m) (shift_term k) (shift_term n) (shift_term J) (shift_term E) (shift_term F) (shift_term u) (Var 0));
 [apply under;exact PR|apply under;exact PH|apply under;exact PI|apply under;exact PB|do 2 eapply and_right;apply here|].
 match goal with |-derives ?L _=>change (derives L (Le (Var 0) (wsize (rename_term Datatypes.S n) (rename_term Datatypes.S u)))) end;rewrite <-(wsize_ren n u Datatypes.S). eapply and_left;apply here.
Defined.
Definition construct G I P N Q m k n E F u (R:derives G (resources I P N Q m n u)) (H:derives G (input I N Q m k n E F u)):
 derives G (result I P N k n E F u).
Proof.
 assert (MI:derives G (ArithmeticFusedSpineDuplicate.identity_origin I (src P))) by (get R).
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite resources_ren in PR. pose proof (renaming _ _ Datatypes.S H) as PH;rewrite input_ren in PH.
 eapply ex_elim;[exact (ArithmeticFusedSpineIdentity.fresh_identity G I k (and_left _ _ _ MI) ltac:(get H))|].
 unfold result,BEx;apply fresh_exists;apply and_intro;[eapply and_left;apply here|].
 eapply (shift_argument _ (upI Datatypes.S I) (upP Datatypes.S P) (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S Q) (shift_term m) (shift_term k)
 (shift_term n) (Var 0) (shift_term E) (shift_term F) (shift_term u));[apply under;exact PR|apply under;exact PH|eapply and_right;apply here|eapply and_left;apply here].
Defined.
End ArithmeticFusedSpineComparison.
Print Assumptions ArithmeticFusedSpineComparison.construct.
