(** An observed substitution at arbitrary cutoff projects under any
    retained binder. Each child has its own original substitution and
    ReadN receipt, a strictly smaller script, and its full greedy history at
    the unchanged sweep length. Either child can be projected again. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders
 ArithmeticFusedSymbolicPlateauSweep ArithmeticFusedSymbolicPlateauReplay ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticProductResidualHistories
 ArithmeticGreedyProductProjection ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax.
Module ArithmeticFusedSymbolicRecursiveBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation binder:=ArithmeticCapturedBinderRead.binder. Local Abbreviation script:=ArithmeticCapturedBinderRead.script.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Definition cell Q (pass:nat->term) n k U t raw h val rounds L:=And (frm pass)(And (row Q n k U t raw h val)(hist (pass 0)(pass 5)n raw val rounds L)).
Lemma cell_ren Q pass n k U t raw h val rounds L f:rename_formula f (cell Q pass n k U t raw h val rounds L)=
 cell (rename_parameters f Q)(ren f pass)(rn f n)(rn f k)(rn f U)(rn f t)(rn f raw)(rn f h)(rn f val)(rn f rounds)(rn f L).
Proof. unfold cell;cbn [rename_formula];rewrite ArithmeticParallelPassObservation.frame_rename,ArithmeticCapturedBinderRows.row_ren,ArithmeticNormalHistorySyntax.history_rename;reflexivity. Qed.
Definition children Q pass mode n k U A B raw h val rounds (p:nat->term) L C:=
 And (Eq raw (binder mode (p 1)(p 2)))(And (Eq val (binder mode (p 5)(p 6)))
 (And (fact (syntax_table Q)(Succ(syntax_bound Q)) Shift [Zero;U;p 0])
 (And (Le (Succ(p 3)) h)(And (Le (Succ(p 4)) h)
 (And (cell Q pass n k U A (p 1)(p 3)(p 5) rounds L)
 (cell Q pass (Succ n)(Succ k)(p 0) B (p 2)(p 4)(p 6) rounds C)))))).
Definition complete G Q pass mode n k U A B raw h val rounds (p:nat->term) a b L C
 (src:derives G (fields Q mode n k U A B raw h val p))(ms:derives G (frm pass))
 (sw:derives G (ArithmeticGreedyProductProjection.Binder.fields (ArithmeticBinaryConstructors.tag(ArithmeticCapturedBinderRead.node mode)) (pass 0)(pass 5)n (p 1)(p 2) val rounds a b L C)):
 derives G (children Q pass mode n k U A B raw h val rounds p L C).
Proof.
 assert (eq0:derives G (Eq (binder mode a b)(binder mode (p 5)(p 6)))) by (eapply transitivity;[apply symmetry;field sw|field src]).
 pose (ea:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq0). pose (eb:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq0).
 assert (da:derives G (hist (pass 0)(pass 5)n (p 1)(p 5) rounds L)).
 { eapply (ArithmeticFusedSymbolicPlateauSweep.rename_history G pass n (p 1)(p 1)a (p 5));[apply eq_reflexivity|exact ea|field sw]. }
 assert (db:derives G (hist (pass 0)(pass 5)(Succ n)(p 2)(p 6) rounds C)).
 { eapply (ArithmeticFusedSymbolicPlateauSweep.rename_history G pass (Succ n)(p 2)(p 2)b (p 6));[apply eq_reflexivity|exact eb|field sw]. }
 pose (dec:=ArithmeticCapturedBinderRows.scripts G mode h (p 3)(p 4) ltac:(field src)).
 unfold children,cell;repeat first [field src|field dec|exact ms|exact da|exact db|apply and_intro].
Defined.
Definition at_fields G Q pass mode n k U A B raw h val rounds H p X (ms:derives G (frm pass))
 (src:derives G (fields Q mode n k U A B raw h val p))(path:derives G (hist (pass 0)(pass 5)n raw val rounds H))
 (use:forall J f obs L C,mv G J f->derives J (children (rename_parameters f Q) obs mode (rn f n)(rn f k)(rn f U)(rn f A)(rn f B)
 (rn f raw)(rn f h)(rn f val)(rn f rounds)(ren f p)L C)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticProductResidualHistories.Binder.from_history mode G pass n (p 1)(p 2) raw val rounds H);[exact ms|field src|exact path|].
 intros J f obs a b L C m fo sw. pose proof (m _ src) as re;rewrite ArithmeticCapturedPairedBinders.fields_ren in re.
 eapply (use J f obs L C m);eapply complete;[exact re|exact fo|exact sw].
Qed.
Definition descend G Q pass mode n k U t A B raw h val rounds H X (mq:derives G (conditions Q))
 (entry:derives G (cell Q pass n k U t raw h val rounds H))(shape:derives G (Eq t(binder mode A B)))
 (use:forall J f obs p L C,mv G J f->derives J (children (rename_parameters f Q) obs mode (rn f n)(rn f k)(rn f U)(rn f A)(rn f B)
 (rn f raw)(rn f h)(rn f val)(rn f rounds)p L C)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticCapturedPairedBinders.one G Q mode n k U t A B raw h val X mq shape);[field entry|].
 intros J f p m src;pose proof (m _ entry) as en;rewrite cell_ren in en.
 eapply (at_fields J (rename_parameters f Q)(ren f pass) mode (rn f n)(rn f k)(rn f U)(rn f A)(rn f B)(rn f raw)(rn f h)(rn f val)(rn f rounds)(rn f H) p);
 [field en|exact src|field en|].
 intros K g obs L C move step;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in step;repeat rewrite ArithmeticEquality.rename_term_comp in step.
 exact (use K (fun i=>g(f i)) obs (ren g p)L C (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) step).
Qed.
Definition from_retained G Q n k U body B val cls name result h j (a b p q left right:nat->term) r
 (trace:ArithmeticFusedSymbolicPlateauReplay.replay G Q n k U body B val cls name result h j p q)
 (fl:derives G (frm left))(fr:derives G (frm right))(sw:derives G (ArithmeticFusedSymbolicPlateauSweep.aligned a b p q left right n r name result)):
 derives G (And (cell Q left (Succ n)(Succ k)(p 0) body (p 2)(p 4) result r (a 6))
 (cell Q right (Succ n)(Succ k)(p 0) B (q 2)(q 4)(q 6) r (b 6))).
Proof. destruct trace;unfold cell;repeat first [assumption|field sw|apply and_intro]. Defined.
End ArithmeticFusedSymbolicRecursiveBinder.
Print Assumptions ArithmeticFusedSymbolicRecursiveBinder.descend.
Print Assumptions ArithmeticFusedSymbolicRecursiveBinder.from_retained.
