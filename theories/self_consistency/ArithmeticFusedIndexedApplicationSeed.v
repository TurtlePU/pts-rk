(** The initial reduction count comes from the specific substitution and
    readback of the frozen source row, before any paid insertion occurs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticEquality ArithmeticDomainSyntax ArithmeticFusedZeroFrameProvider ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticReadbackWitness ArithmeticElementaryNaturalityResult
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax
 ArithmeticOffsetReadback ArithmeticReadbackCostProgram ArithmeticReadbackStandardOutput ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedIndexedApplicationReplay ArithmeticFusedIndexedApplicationSquare ArithmeticFusedIndexedApplicationRead.
Module ArithmeticFusedIndexedApplicationSeed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound. Local Abbreviation syn:=ArithmeticTypingOffsetParameters.src_original.
Local Abbreviation aux:=ArithmeticTypingOffsetParameters.src_aux. Local Abbreviation p0:=ArithmeticTypingOffsetParameters.standards.
Local Abbreviation state:=ArithmeticFusedIndexedApplicationSquare.state.
Local Abbreviation mo:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation costs q K:=(ArithmeticReadbackCostProgram.model (ArithmeticOffsetReadback.cost (p0 q))
 (ArithmeticStandardOffsetSetup.src_original (p0 q)) (Succ (ArithmeticStandardOffsetSetup.src_bound (p0 q))) K).
Local Abbreviation count q n s j V:=(ArithmeticStandardOffsetSyntax.source (p0 q) n s j V).
Local Abbreviation read q n s d V:=(ArithmeticNormalizedFacts.fact (aux q) (Succ (low q)) ArithmeticNormalizedProgram.ReadN [n;s;d;V]).
Local Abbreviation st q u B s:=(fact (syn q) (Succ (low q)) Substitute [Zero;u;B;s]).
Local Abbreviation sc q n s:=(fact (syn q) (Succ (low q)) Scope [n;s]).

Local Ltac step_mv:=intros H m;apply under;exact (renaming _ _ S m).
Definition count_read G q n s d V K goal (mq:derives G (ArithmeticTypingOffsetSetup.conditions q)) (mk:derives G (costs q K))
 (r:derives G (read q n s d V)) (take:forall H f,mo G H f->forall j,derives H (Le j (rn f d))->
 derives H (count (qr f q) (rn f n) (rn f s) j (rn f V))->derives H (rename_formula f goal)):derives G goal.
Proof.
 pose proof (ArithmeticFusedIndexedApplicationReplay.receipt G q n s d V K mq mk r) as ct.
 unfold ArithmeticReadbackStandardOutput.result in ct;eapply ex_elim;[exact ct|].
 eapply (take _ S);[step_mv|eapply and_left;apply here|do 2 eapply and_right;apply here].
Defined.
Definition selected G q w c R T n u B V s d K goal
 (mq:derives G (ArithmeticTypingOffsetSetup.conditions q)) (mk:derives G (costs q K))
 (mr:derives G (model c R (Succ c))) (mt:derives G (ArithmeticNormalizedFacts.model c R (Succ c) T (Succ c)))
 (paid:derives G (Le c (low q))) (br:derives G (Le s c)) (cd:derives G (Le d c))
 (raw:derives G (fact R (Succ c) Substitute [Zero;u;B;s])) (shape:derives G (fact R (Succ c) Scope [n;s]))
 (rr:derives G (ArithmeticNormalizedFacts.fact T (Succ c) ArithmeticNormalizedProgram.ReadN [n;s;d;V]))
 (take:forall H f,mo G H f->forall j,derives H (state (qr f q) (rn f w) (rn f c) (rn f n) (rn f u) (rn f B) (rn f V) j (rn f s))->
 derives H (rename_formula f goal)):derives G goal.
Proof.
 pose proof (ArithmeticTypingOffsetSetup.source_original _ _ mq) as dst. pose proof (ArithmeticTypingOffsetSetup.source_auxiliary _ _ mq) as norm.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ Substitute _ paid mr dst raw) as true_sub.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ Scope _ paid mr dst shape) as true_scope.
 pose proof (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ R (syn q) T (aux q) ArithmeticNormalizedProgram.ReadN _
 paid paid mr dst mt norm rr) as true_read.
 eapply (count_read G q n s d V K goal mq mk true_read);intros H f move j bound path.
 eapply (take H f move j);apply and_intro;[eapply transitive;[exact bound|exact (move _ cd)]|apply and_intro].
 - eapply transitive;[exact (move _ br)|apply ArithmeticFusedIndexedApplicationSquare.cost_price].
 - pose proof (move _ true_sub) as su;rewrite fact_rename in su.
   pose proof (move _ true_scope) as sc';rewrite fact_rename in sc'.
   apply and_intro;[exact su|apply and_intro;[exact sc'|exact path]].
Defined.
Definition continuation G q w c n u B V goal:=forall H f,mo G H f->forall j s,
 derives H (state (qr f q) (rn f w) (rn f c) (rn f n) (rn f u) (rn f B) (rn f V) j s)->derives H (rename_formula f goal).
Lemma compose_parameters g f q:qr g (qr f q)=qr (fun i=>g (f i)) q.
Proof. unfold qr;rewrite ArithmeticTypingOffsetParameters.map_parameters_compose;apply ArithmeticTypingOffsetParameters.map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp. Qed.
Definition carry G H f q w c n u B V goal (mv:mo G H f) (take:continuation G q w c n u B V goal):
 continuation H (qr f q) (rn f w) (rn f c) (rn f n) (rn f u) (rn f B) (rn f V) (rename_formula f goal).
Proof. intros K g go j s row;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite compose_parameters,!ArithmeticEquality.rename_term_comp in row.
 eapply (take K (fun i=>g (f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ mv go));exact row. Defined.
Definition read_point G q w c R T n u B V s K goal
 (mq:derives G (ArithmeticTypingOffsetSetup.conditions q)) (mk:derives G (costs q K))
 (mr:derives G (model c R (Succ c))) (mt:derives G (ArithmeticNormalizedFacts.model c R (Succ c) T (Succ c)))
 (paid:derives G (Le c (low q))) (br:derives G (Le s c))
 (point:derives G (ArithmeticElementaryNaturalityResult.point c R c T n u B V s))
 (take:continuation G q w c n u B V goal):derives G goal.
Proof.
 pose proof (and_left _ _ _ point) as st0;pose proof (and_left _ _ _ (and_right _ _ _ point)) as sc0.
 pose proof (and_right _ _ _ (and_right _ _ _ point)) as rr.
 unfold ArithmeticReadbackWitness.witness in rr;eapply ex_elim;[exact rr|].
 match goal with |- derives (?h::?L) _=>assert (mv:mo G (h::L) S) by step_mv;pose proof (here L h) as cert end.
 pose proof (mv _ mq) as mq';rewrite ArithmeticTypingOffsetSetup.conditions_rename in mq'.
 pose proof (mv _ mk) as mk';rewrite ArithmeticReadbackCostProgram.model_rename,ArithmeticOffsetReadback.cost_rename in mk'.
 pose proof (mv _ mr) as mr';rewrite model_rename in mr'. pose proof (mv _ mt) as mt';rewrite ArithmeticNormalizedFacts.model_rename in mt'.
 pose proof (mv _ st0) as st';rewrite fact_rename in st'. pose proof (mv _ sc0) as sc';rewrite fact_rename in sc'.
 eapply (selected _ (qr S q) (shift_term w) (shift_term c) (shift_term R) (shift_term T) (shift_term n) (shift_term u)
 (shift_term B) (shift_term V) (shift_term s) (Var 0) (shift_term K) (shift_formula goal) mq' mk' mr' mt' (mv _ paid) (mv _ br)
 (and_left _ _ _ cert) st' sc' (and_right _ _ _ cert)).
 intros H f go j sq;eapply (carry _ _ _ _ _ _ _ _ _ _ _ mv take H f go j (rn f (shift_term s)));exact sq.
Defined.
Definition at_tables G q w c R T n u B V K goal
 (mq:derives G (ArithmeticTypingOffsetSetup.conditions q)) (mk:derives G (costs q K))
 (mr:derives G (model c R (Succ c))) (mt:derives G (ArithmeticNormalizedFacts.model c R (Succ c) T (Succ c)))
 (paid:derives G (Le c (low q))) (done0:derives G (ArithmeticElementaryNaturalityResult.result c R c T n u B V))
 (take:continuation G q w c n u B V goal):derives G goal.
Proof.
 unfold ArithmeticElementaryNaturalityResult.result in done0;eapply ex_elim;[exact done0|].
 match goal with |-derives (?h::?J) _=>assert (mv:mo G (h::J) S) by step_mv;pose proof (here J h) as r end.
 pose proof (mv _ mq) as qm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in qm.
 pose proof (mv _ mk) as km;rewrite ArithmeticReadbackCostProgram.model_rename,ArithmeticOffsetReadback.cost_rename in km.
 pose proof (mv _ mr) as rm;rewrite model_rename in rm.
 pose proof (mv _ mt) as tm;rewrite ArithmeticNormalizedFacts.model_rename in tm.
 eapply (read_point _ (qr S q) (shift_term w) (shift_term c) (shift_term R) (shift_term T) (shift_term n) (shift_term u) (shift_term B) (shift_term V)
 (Var 0) (shift_term K) (shift_formula goal) qm km rm tm (mv _ paid) (and_left _ _ _ r) (and_right _ _ _ r) (carry _ _ _ _ _ _ _ _ _ _ _ mv take)).
Defined.
End ArithmeticFusedIndexedApplicationSeed.
Print Assumptions ArithmeticFusedIndexedApplicationSeed.at_tables.
