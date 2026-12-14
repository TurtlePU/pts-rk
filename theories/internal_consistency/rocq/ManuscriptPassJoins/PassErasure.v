(** Assemble a signed pass edge at a firing application, and compare
    instantiated dependent classifiers when both selected operands change. *)
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptPassJoins Require BetaJoin.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticBinaryConstructors
  ArithmeticPositiveMonotonicity ArithmeticRelativeModelCarrier ArithmeticStandardProgressSetup
  ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticTermTowerBounds ArithmeticSuccessorDeductions
  ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation six V H R W := (TypingProgram.model V R (Succ W) H).
Local Abbreviation sc W R n t := (fact R (Succ W) Scope [n;t]).
Local Abbreviation sub W R u b x := (fact R (Succ W) Substitute [Zero;u;b;x]).
Local Abbreviation dummy := TypingProgram.dummy.
Local Abbreviation red := (SignedRows.redex dummy).
Local Abbreviation lam := TypingProgram.lam.
Local Abbreviation ap := TypingProgram.ap.
Definition path V H n cap x y := SignedFamily.answer (SignedApplication.frame V H Zero Zero n) cap x y.
Lemma path_ren V H n cap x y f : rename_formula f (path V H n cap x y) =
  path (rn f V) (rn f H) (rn f n) (rn f cap) (rn f x) (rn f y).
Proof. apply SignedFamily.answer_ren. Qed.

Lemma written G V H n p x y (d : derives G (SignedRows.row V H n p x y)) :
  derives G (path V H n V x y).
Proof. exact (SignedFamily.write _ (SignedApplication.frame V H Zero Zero n) _ _ _ _ d
  (Workspace.field _ _ _ _ _ 1 d)). Qed.

Local Lemma open_path G P L V K W R n cap x y F (old : derives G (six P L R W))
  (new : derives G (six V K R W)) (grow : derives G (Le P V))
  (p : derives G (path P L n cap x y))
  (use : forall J f, ArithmeticSourceModelWitnesses.extends G J f -> forall d,
    derives J (Le d (rn f P)) -> derives J (Le (rn f x) (rn f P)) ->
    derives J (SignedRows.row (rn f V) (rn f K) (rn f n) d (rn f x) (rn f y)) ->
    derives J (rename_formula f F)) : derives G F.
Proof.
  eapply SignedFamily.open_answer; [exact p|]; intros J f mv d _ row.
  pose proof (mv _ old) as O; pose proof (mv _ new) as N; rewrite TypingViews.model_ren in O,N.
  apply (use J f mv d (Workspace.field _ _ _ _ _ 1 row) (Workspace.field _ _ _ _ _ 2 row)).
  apply and_intro.
  - eapply transitive; [exact (and_left _ _ _ row) |
      exact (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (mv _ grow))].
  - eapply ArithmeticPositiveMonotonicity.use_included.
    + eapply (ArithmeticRelativeModelCarrier.included_models J TypingProgram.program);
        [exact (mv _ grow)|apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|exact O|exact N].
    + exact (and_left _ _ _ row).
    + exact (and_right _ _ _ row).
Qed.

Local Lemma red_ren b u f : rn f (red b u) = red (rn f b) (rn f u).
Proof. unfold SignedRows.redex; rewrite !ArithmeticBinaryConstructors.binary_rename; reflexivity. Qed.
Local Ltac carry mv premise witness :=
  pose proof (mv _ premise) as witness;
  rewrite ?TypingViews.model_ren,?fact_rename in witness; cbn [List.map rename_term] in witness.
Local Ltac budget mv premise name :=
  pose proof (mv _ premise) as name; cbn [rename_formula] in name;
  unfold BetaJoin.limit in name; rewrite ArithmeticTermTowerBounds.iterate_rename in name.
Local Ltac left_field H i := eapply transitive;
  [exact (Workspace.field _ _ _ _ _ i H) | apply ArithmeticAdditionCancellation.extend_right].
Local Ltac right_bound H := eapply transitive; [exact H|apply ArithmeticDigitBounds.extend_left].

Theorem append G P L V K W R n cap z b v y (old : derives G (six P L R W))
  (new : derives G (six V K R W)) (grow : derives G (Le P V))
  (room : derives G (Le (BetaJoin.limit (Add W P)) V))
  (ann : derives G (sc W R n dummy)) (body : derives G (sc W R (Succ n) b))
  (arg : derives G (sc W R n v)) (actual : derives G (sub W R v b y))
  (prefix : derives G (path P L n cap z (red b v))) :
  derives G (path V K n V z y).
Proof.
  eapply (open_path _ _ _ _ _ _ _ _ _ _ _ _ old new grow prefix).
  intros J f mv d db zb row; rewrite path_ren; rewrite red_ren in row.
  carry mv new m. carry mv ann a. carry mv body s. carry mv arg u. carry mv actual h.
  budget mv room fee.
  apply written with (p:=BetaJoin.finish_code (rn f b) (rn f v) d).
  eapply BetaJoin.finish; [exact m|exact fee| |exact a|exact s|exact u|exact h|exact row].
  intros [|[|[|[|[|[|[|[|[|i]]]]]]]]]; cbn [SignedRows.regs nth];
    first [apply zero|left_field u 0|left_field s 1|left_field u 1|left_field h 3|
           right_bound db|right_bound zb|destruct i;apply zero].
Qed.

Theorem contracta G P L V K W R n cap s u x t v y (old : derives G (six P L R W))
  (new : derives G (six V K R W)) (grow : derives G (Le P V))
  (room : derives G (Le (BetaJoin.limit (Add W P)) V))
  (ann : derives G (sc W R n dummy))
  (ls : derives G (sc W R (Succ n) s)) (lu : derives G (sc W R n u))
  (rs : derives G (sc W R (Succ n) t)) (rv : derives G (sc W R n v))
  (lc : derives G (sub W R u s x)) (rc : derives G (sub W R v t y))
  (edge : derives G (path P L n cap (red s u) (red t v))) :
  derives G (path V K n V x y).
Proof.
  eapply (open_path _ _ _ _ _ _ _ _ _ _ _ _ old new grow edge).
  intros J f mv d db _ row; rewrite path_ren; rewrite !red_ren in row.
  carry mv new m. carry mv ann a. carry mv ls b. carry mv lu c.
  carry mv rs h. carry mv rv i. carry mv lc l. carry mv rc r.
  budget mv room fee.
  apply written with (p:=BetaJoin.both_code (rn f s) (rn f u) (rn f t) (rn f v) d).
  eapply BetaJoin.both; [exact m|exact fee| |exact a|exact b|exact c|exact h|exact i|exact l|exact r|exact row].
  intros [|[|[|[|[|[|[|[|j]]]]]]]]; cbn [SignedRows.regs nth];
    first [left_field c 0|left_field b 1|left_field c 1|left_field l 3|left_field h 1|
           left_field i 1|left_field r 3|right_bound db|destruct j as [|[|j]];apply zero].
Qed.

(** Two actual recursive signed edges and the erasure square's original
    substitution are enough to close the firing application. *)
Theorem fire G S H P L V K W R n ef eu f u b v y
  (src : derives G (six S H R W)) (app : derives G (six P L R W))
  (dst : derives G (six V K R W)) (raw : derives G (model W R (Succ W)))
  (ar : derives G (Le (Receiver.raw_width S) W)) (ap_room : derives G (Le (Receiver.width S) P))
  (grow : derives G (Le P V)) (room : derives G (Le (BetaJoin.limit (Add W P)) V))
  (initial_arg : derives G (sc W R n u)) (fn : derives G (sc W R n (lam dummy b)))
  (arg : derives G (sc W R n v)) (actual : derives G (sub W R v b y))
  (operator : derives G (path S H n ef f (lam dummy b))) (operand : derives G (path S H n eu u v)) :
  derives G (path V K n V (ap f u) y).
Proof.
  pose (children := Receiver.application_answers G S H W R P L n ef eu f (lam dummy b) u v
    src app raw initial_arg fn ar ap_room operator operand).
  pose (parts := ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R n dummy b raw fn).
  exact (append G P L V K W R n _ _ b v y app dst grow room
    (and_left _ _ _ parts) (and_right _ _ _ parts) arg actual children).
Qed.
Print Assumptions fire.

(** The body path lives under the binder. The two substitutions may use
    distinct erased operands; each output is fixed by its own original row. *)
Theorem families G S H A O P L V K W R n eb eu s t u v x y
  (src : derives G (six S H R W)) (abs : derives G (six A O R W))
  (app : derives G (six P L R W)) (dst : derives G (six V K R W))
  (raw : derives G (model W R (Succ W)))
  (reserve : derives G (Le (SignedApplication.base S dummy) W))
  (abs_room : derives G (Le (ChurchCongruence.shell S dummy) A))
  (ar : derives G (Le (Receiver.raw_width A) W)) (ap_room : derives G (Le (Receiver.width A) P))
  (grow : derives G (Le P V)) (room : derives G (Le (BetaJoin.limit (Add W P)) V))
  (source_body : derives G (sc W R (Succ n) s)) (source_arg : derives G (sc W R n u))
  (target_fn : derives G (sc W R n (lam dummy t))) (target_arg : derives G (sc W R n v))
  (left : derives G (sub W R u s x)) (right : derives G (sub W R v t y))
  (bodies : derives G (path S H (Succ n) eb s t)) (args : derives G (path S H n eu u v)) :
  derives G (path V K n V x y).
Proof.
  pose (parts := ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R n dummy t raw target_fn).
  pose (annotation := and_left _ _ _ parts).
  pose (fn := ChurchCongruence.abstract G S H R W A O n dummy eb s t src abs raw annotation reserve abs_room bodies).
  pose (operand := ChurchCongruence.copy G S H R (Succ W) A O n eu u v src abs
    (ChurchCongruence.includes _ _ _ _ abs_room) args).
  pose (edge := Receiver.application_answers G A O W R P L n _ eu (lam dummy s) (lam dummy t) u v
    abs app raw source_arg target_fn ar ap_room fn operand).
  exact (contracta G P L V K W R n _ s u x t v y app dst grow room annotation source_body source_arg
    (and_right _ _ _ parts) target_arg left right edge).
Qed.
Print Assumptions families.
