(** Common entrance for literal equality rules. Each handler sees its
    original guards and children at the input digit of that same rule. *)
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require SourceAmbient PaidOccurrence PriorOccurrence OccurrenceRows PhysicalPremise StagePrices.
From ManuscriptPassSize Require SourceSlots.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteChoiceConstruction ArithmeticTreeCodes ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction
 ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticTypedSourceApplicationRules.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation bill:= (ArithmeticTermTowerBounds.iterate StagePrices.storage).

Lemma compose G e f g c v (P:PaidOccurrence.input G (act g (act f e)) (rn g(rn f c)) v) :
 PaidOccurrence.input G (act (fun i=>g(f i)) e) (rn (fun i=>g(f i))c) v.
Proof.
 destruct P as [ctx root mark rw rc sw]. constructor.
 - rewrite <-SourceAmbient.data_ren,<-ArithmeticDomainSyntax.rename_formula_comp,!SourceAmbient.data_ren;exact ctx.
 - unfold act in *;rewrite !rename_term_comp in root;exact root.
 - unfold PaidOccurrence.before,act in *;rewrite !rename_term_comp in mark;exact mark.
 - unfold act in *;rewrite !rename_term_comp in rw;exact rw.
 - unfold act in *;rewrite !rename_term_comp in rc;exact rc.
 - unfold act in *;rewrite !rename_term_comp in sw;exact sw.
Qed.

Theorem stage G e c d D x y A n (ctx:derives G(SourceAmbient.data e))
 (num:derives G(fact(e 1)(Succ(e 0))Natural(d::n::nil))) (pos:derives G(Le(Succ Zero)c))
 (go:forall J f v, mv G J f -> PaidOccurrence.input J (act f e)(rn f c)v ->
  derives J (OccurrenceRows.packet (act f e)(bill v)(rn f n)(rn f x)(rn f y))) :
 derives G(Occurrence.task e c(ej d D x y A)).
Proof.
 eapply OccurrenceRows.publish;[exact (and_left _ _ _ (and_left _ _ _ ctx))|exact num|].
 intros I f z m root last. pose proof(m _ ctx)as data;rewrite SourceAmbient.data_ren in data.
 eapply PaidOccurrence.fund;[exact data|exact(m _ pos)|exact root|exact last|].
 intros J g v u slot. pose (run:=go J _ v (Supply.join _ _ _ _ _ m u) (compose _ _ _ _ _ _ slot)).
 rewrite <- (rename_term_comp n g f), <- (rename_term_comp x g f), <- (rename_term_comp y g f) in run.
 eapply ArithmeticFiniteChoiceConstruction.same_formula;[exact run|]. apply Occurrence.packet_ext.
 intros j;unfold sites,act;rewrite !rename_term_comp;reflexivity.
Qed.

Theorem child G e cs c d D x y A n v (slot:PaidOccurrence.input G e c v)
 (le:derives G(Le cs c)) (num:derives G(fact(e 1)(Succ(e 0))Natural(d::n::nil)))
 (C:derives G(ArithmeticSourcePremiseInduction.child schema e cs (ej d D x y A))):
 derives G(OccurrenceRows.packet e v n x y).
Proof.
 destruct slot as [ctx root digit rw rc sw].
 exact (PhysicalPremise.read _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ ctx) le root num digit C).
Qed.
Print Assumptions stage.

Lemma selected G J e cs c d D x y A n v f (m:mv G J f) (slot:PaidOccurrence.input J (act f e)(rn f c)v)
 (le:derives G(Le cs c)) (num:derives G(fact(e 1)(Succ(e 0))Natural(d::n::nil)))
 (C:derives G(ArithmeticSourcePremiseInduction.child schema e cs(ej d D x y A))) :
 derives J(OccurrenceRows.packet (act f e) v (rn f n)(rn f x)(rn f y)).
Proof.
 pose proof(m _ C)as ch;rewrite ArithmeticSourcePremiseInduction.child_rename,ArithmeticTypedSourceApplicationRules.ej_rename in ch.
 pose proof(m _ num)as nd;rewrite fact_rename in nd.
 exact(child _ _ _ _ _ _ _ _ _ _ _ slot (m _ le) nd ch).
Qed.
