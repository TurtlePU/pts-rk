(** Recompute the context and its lookup at the physical receiver. Both
    source rows can live in independently allocated scratch models. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedContextRecovery ArithmeticCallSyntax ArithmeticContextLookupModelSyntax
  ArithmeticTermTowerBounds ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses.
From ManuscriptPassVariableDeletion Require Recovered.
From ManuscriptArithmeticTyping Require Import TypingProgram.
Import ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation row W R := (fact R (Succ W)).
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition basis n D := ArithmeticFusedContextRecovery.capacity (invoke Context [n;D]).
Definition allowance n D := ArithmeticContextLookupModelSyntax.completion_limit (basis n D).

Lemma basis_ren n D f : rn f (basis n D) = basis (rn f n) (rn f D).
Proof. unfold basis; rewrite ArithmeticFusedContextRecovery.capacity_rename, ArithmeticCallSyntax.invoke_rename; reflexivity. Qed.
Lemma allowance_ren n D f : rn f (allowance n D) = allowance (rn f n) (rn f D).
Proof. unfold allowance; rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename,basis_ren;reflexivity. Qed.
Definition context_levels := ArithmeticTermTowerBounds.height (basis (Var 0) (Var 1)).
Definition levels := 76 + context_levels.

Lemma price G n D b (depth:derives G (Le n b)) (ctx:derives G (Le D b)) :
  derives G (Le (allowance n D) (it levels b)).
Proof.
  pose (e:=fun i:nat => match i with 0=>n | _=>D end).
  assert (bounded_fields:forall i, derives G (Le (e i) b)) by (intros []; assumption).
  pose proof (ArithmeticTermTowerBounds.expression_bound (basis (Var 0) (Var 1)) G e b bounded_fields) as h.
  unfold basis in h;rewrite ArithmeticFusedContextRecovery.capacity_subst, ArithmeticCallSyntax.invoke_subst in h.
  eapply transitive;[apply Recovered.price|]. unfold levels;rewrite ArithmeticTermTowerBounds.iterate_add.
  apply ArithmeticTermTowerBounds.monotone;exact h.
Qed.

Theorem from_donors G B P H T W R n D i U
  (mb:derives G (raw B P)) (mh:derives G (raw H T)) (mw:derives G (raw W R))
  (ctx:derives G (row B P Context [n;D])) (given:derives G (row H T Lookup [D;i;U]))
  (range:derives G (Le (Succ i) n)) (room:derives G (Le (allowance n D) W)) :
  derives G (row W R Lookup [D;i;U]).
Proof.
  eapply ex_elim; [exact (ArithmeticOriginalModelExistence.exists_model G (basis n D) (Succ (basis n D)))|].
  match goal with |- derives (?a :: _) _ => pose (mv:=ArithmeticSourceModelWitnesses.under_binder G a) end.
  pose proof (mv _ mb) as m0; pose proof (mv _ mh) as m1; pose proof (mv _ mw) as m2.
  rewrite model_rename in m0,m1,m2.
  pose proof (mv _ ctx) as c; pose proof (mv _ given) as l; rewrite fact_rename in c,l.
  pose proof (mv _ room) as r; cbn [rename_formula] in r; rewrite allowance_ren in r.
  unfold shift_formula;rewrite fact_rename; cbn [map rename_term].
  match goal with |- derives (?F::?I) _ => pose proof (and_right _ _ _ (here I F)) as aux end.
  unfold shift_term in aux;rewrite basis_ren in aux.
  eapply Recovered.lookup; [exact aux| exact m2|exact m1|exact r| |exact (mv _ range)|exact l].
  eapply ArithmeticFusedContextRecovery.recover;[exact m0|exact aux|apply reflexive|exact c|apply reflexive].
Qed.
Print Assumptions from_donors.

From ManuscriptRoundPropagation Require Actions Bank Room.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPassLabels Require PairedVariable.
From ManuscriptPassPreservation Require VariableCertificate VariablePremises.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require HeadFacts.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews.

Lemma levels_value : levels = 188. Proof. lazy;reflexivity. Qed.

Theorem at_round G (p a:RoundLogic.env) v R B P H T i idx
  (models:derives G (Bank.models (Room.records v R a))) (base:derives G (raw B P)) (donor:derives G (raw H T))
  (ctx:derives G (row B P Context [p 0;p 1])) (given:derives G (row H T Lookup [p 1;i;p 3]))
  (depth:derives G (Le (p 0) (it 1092 v))) (types:derives G (Le (p 1) (it 1092 v)))
  (grades:derives G (Le (p 2) (Room.raw v))) (grade:derives G (Le (p 4) (Room.raw v)))
  (scope:derives G (row (Room.raw v) R Scope [p 0;var idx]))
  (number:derives G (row (Room.raw v) R Natural [idx;i]))
  (at_index:derives G (HeadFacts.lookup (Room.six v) (a 0) (p 2) i (p 4)))
  (wf:derives G (VariablePremises.wf (Room.six v) (a 0) (p 0) (p 1) (p 2))) :
  derives G (Actions.output p (Room.records v R a) (var idx) (var idx)).
Proof.
  pose (dest:=and_left _ _ _ models). pose (rest:=and_right _ _ _ models).
  pose (six:=and_left _ _ _ rest). pose (marks:=and_left _ _ _ (and_right _ _ _ rest)).
  pose (inside:=ArithmeticScopeViews.variable_bound _ _ _ _ _ _ dest scope number).
  pose proof (price _ _ _ _ depth types) as fee;rewrite levels_value,<-ArithmeticTermTowerBounds.iterate_add in fee.
  pose (receipt:=from_donors _ _ _ _ _ _ _ _ _ _ _ base donor dest ctx given inside fee).
  pose (growth:=ArithmeticTermTowerBounds.height_monotone 1092 1280 ltac:(lia) G v).
  assert (space:derives G (VariableCertificate.room (Room.six v) (Room.raw v) (p 0) (p 1) (p 2) (p 4) (Room.raw v))).
  { unfold VariableCertificate.room;rewrite Room.raw_to_six.
    repeat apply and_intro;first [exact grades|exact grade|apply reflexive|
      exact (transitive _ _ _ _ depth growth)|exact (transitive _ _ _ _ types growth)]. }
  apply (Actions.put _ _ _ (VariablePremises.proof_of idx));apply and_intro.
  - exact (VariableCertificate.construct _ _ _ _ _ _ _ _ _ _ _ _ _ six space wf at_index number receipt).
  - apply (PairedVariable.mark_variable _ _ _ _ _ marks (Workspace.field _ _ _ _ _ 0 number)).
    rewrite Room.raw_to_six;apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Print Assumptions at_round.
