(** Allocate the finite stages over two fixed Horn tables. The positive and
    negative laws read the original zero-index fact in the supplied raw model. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticQuantifierBlocks
 ArithmeticBoundedBlockMapping ArithmeticFiniteSetActions ArithmeticCallBounds.
From ManuscriptObservationCost Require CostProgram.
From ManuscriptArithmeticTerminal Require Import FreshTest SortObservation.
From ManuscriptArithmeticTransport Require Import ObservationGrid.
From ManuscriptArithmeticTransport Require ObserverTable MarkerStates TraceActions ObservationReserve.
From ManuscriptCostedTerminal Require Import MeasuredStages MarkerCost.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation rep:=(represents MeasuredStages.predicate).
Local Abbreviation state:=TraceActions.state.
Definition measured (a:nat->term):=CostProgram.ask(a 3)(a 2)(CostProgram.wt true SortObservation.probe seed probe_mass amount).
Definition background a W R V:=And(ArithmeticCheckerFacts.model W R (Succ W))(And(fact R(Succ W) Natural[nc 0;Zero])
 (And(ObservationProgram.model(a 0) R (Succ W)(a 1))(And(CostProgram.model(a 2)(a 3))
 (And(Le(needed V)(a 0))(measured a))))).
Lemma background_ren a W R V f:rename_formula f(background a W R V)=background(map_terms(rn f)a)(rn f W)(rn f R)(rn f V).
Proof. unfold background,measured,CostProgram.ask,CostProgram.wt;cbn[rename_formula fst snd];rewrite ArithmeticCheckerFacts.model_rename,!fact_rename,
 ArgumentSelection.model_rename,CostProgram.model_ren,MarkerPrice.price_ren;reflexivity. Qed.
Lemma positive G a W R V h (B:derives G(background a W R V))(T:derives G(Le(sort_input h)V)):derives G(seen a Zero(sort_input h)).
Proof.
 pose proof(and_right _ _ _ B) as b;pose proof(and_right _ _ _ b) as m;pose proof(and_right _ _ _ m) as c.
 eapply put;[|apply seed_bound].
 apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ c))].
 change (derives G(ObservationProgram.observes(a 0)(a 1) selected world (sort_input h) SortObservation.probe (SortObservation.witness(sample h)))).
 eapply SortObservation.sort_tag;[exact(and_left _ _ _ m)|exact(and_left _ _ _ b)|].
 eapply transitive;[apply ObservationReserve.size_order;eapply transitive;[apply ObservationReserve.marker_field|exact T]|
 exact(and_left _ _ _ (and_right _ _ _ c))].
Qed.
Lemma impossible G a W R V j (B:derives G(background a W R V))(D:derives G(seen a j var0)):derives G Bot.
Proof.
 eapply view;[exact D|]. intros J f d p k mv row paid;pose proof(mv _ B) as b;rewrite background_ren in b.
 pose proof(and_right _ _ _ b) as rem;pose proof(and_right _ _ _ rem) as mods.
 eapply imp_elim;[eapply FreshTest.rejects;[exact(and_left _ _ _ b)|exact(and_left _ _ _ mods)|exact(and_left _ _ _ rem)]|].
 eapply FreshTest.accept;exact(and_left _ _ _ row).
Qed.
Lemma monotone_at G a V M F i j t (R:derives G(rep a V M F))(B:derives G(Le i j))(J:derives G(Le j M))(T:derives G(state F i t)):
 derives G(state F j t).
Proof. pose proof(ObservationGrid.read _ _ _ _ _ _ _ _ R T) as row.
 eapply ObservationGrid.write;[exact R|exact J|exact(and_left _ _ _ (and_right _ _ _ row))|].
 eapply grow;[exact B|exact(and_right _ _ _ (and_right _ _ _ row))]. Qed.
Lemma monotonic G a V M F (R:derives G(rep a V M F)):derives G(TraceActions.monotonic F M).
Proof.
 pose proof(ObserverTable.push 3 _ _ R) as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite represents_ren in r.
 apply ObserverTable.close_all;do 3 apply imp_intro;eapply monotone_at;[do 3 apply under;exact r|do 2 apply under;apply here|apply under,here|apply here].
Qed.
Lemma seeds G a W R V M F (B:derives G(background a W R V))(tab:derives G(rep a V M F)):derives G(MarkerStates.seeds V F).
Proof.
 pose proof(renaming _ _ S tab) as r;rewrite represents_ren in r.
 pose proof(renaming _ _ S B) as b;rewrite background_ren in b.
 apply all_intro,imp_intro;eapply ObservationGrid.write;[apply under;exact r|apply zero|apply here|].
 apply (positive _ _ _ _ _ _ (under _ _ _ b));apply here.
Qed.
Lemma negative G a W R V M F (B:derives G(background a W R V))(tab:derives G(rep a V M F)):derives G(Not(state F M var0)).
Proof. apply imp_intro.
 pose proof(ObservationGrid.read _ _ _ _ _ _ M var0 (under _ _ _ tab)(here G _)) as row.
 eapply impossible;[apply under;exact B|exact(and_right _ _ _ (and_right _ _ _ row))]. Qed.
Definition laws a V M F:=And(rep a V M F)(And(TraceActions.monotonic F M)(And(MarkerStates.seeds V F)(Not(state F M var0)))).
Theorem allocate G a W R V M (B:derives G(background a W R V)):
 derives G(BEx(ArithmeticFiniteSetActions.capacity(ObservationGrid.length V M))(laws(map_terms sh a)(sh V)(sh M)(Var 0))).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(ObservationGrid.build G MeasuredStages.predicate a V M)].
 pose proof(renaming _ _ S B) as b;rewrite background_ren in b.
 apply and_intro;[apply here|apply and_intro;[eapply monotonic;apply here|]].
 apply and_intro;[eapply seeds|eapply negative];[do 2 apply under;exact b|apply here|do 2 apply under;exact b|apply here].
Qed.
Print Assumptions allocate.
