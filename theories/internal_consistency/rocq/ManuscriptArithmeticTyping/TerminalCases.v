(** A stopped subject of grade zero in the fresh context either has a
    universe classifier or ends in a written conversion. The latter exposes
    the child typing and the exact two erasures and equality it used. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticFormulaActions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticStrongInduction ArithmeticInductionSyntax
 ArithmeticDomainDeductions ArithmeticPrefixRules ArithmeticDigitSubstitution ArithmeticSuccessorDeductions
 ArithmeticBoundedBlockMapping ArithmeticMaximumFunctionality ArithmeticCallCongruence ArithmeticFiniteSetActions ArithmeticBoundedDigits.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts GradeInduction StoppedHead ProbeLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Ltac field F j := let e:=fresh in pose proof (F j) as e;cbn [head_row typing nth snd] in e;exact e.
Theorem inspect G W V R H n c t T Z (M:derives G (TypingProgram.model V R (Succ W) H))
 (Raw:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (P:derives G (typed V H n probe_types probe_grades c t T Zero)) (N:derives G(stopped V H t))
 (seed:forall J f i, moves G J f -> derives J(Eq (sort i) (rn f T)) -> derives J(rename_formula f Z))
 (changed:forall J f p e A B x y, moves G J f ->
   derives J(Eq B (rn f T)) -> derives J(Eq (node CConversion [A;B;p;e]) (rn f c)) ->
   derives J(typed (rn f V) (rn f H) (rn f n) probe_types probe_grades p (rn f t) A Zero) ->
   derives J(fact (rn f H) (Succ (rn f V)) Code [rn f n;A;x]) ->
   derives J(fact (rn f H) (Succ (rn f V)) Code [rn f n;B;y]) ->
   derives J(fact (rn f H) (Succ (rn f V)) Tree [rn f n;e;x;y]) -> derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply (TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family M P).
 intros k ok;destruct k;cbn in ok;try solve [exfalso;intuition discriminate].
 all:intros J f a mv F C S.
 1,3:eapply seed;[exact mv|field F 5].
 - pose proof (mv _ Raw) as raw;rewrite ArithmeticCheckerFacts.model_rename in raw.
   assert (L:derives J(fact (rn f R) (Succ (rn f W)) Lookup [probe_types;a 4;a 5])).
   { eapply (ArithmeticFactTransport.transport _ _ _ _ [a 1;a 4;a 5]);[|exact (S 1 _ _ eq_refl)].
     split;[field F 1|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]. }
   pose proof (ProbeLookup.fresh _ _ _ _ _ raw L) as same.
   assert (E:derives J (Eq (sort (nc 0)) (rn f T))) by (eapply transitivity;[apply symmetry;exact same|field F 5]).
   exact (seed _ _ _ mv E).
 - pose proof (mv _ Raw) as raw;rewrite ArithmeticCheckerFacts.model_rename in raw.
   pose proof (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ raw (S 2 _ _ eq_refl)) as max.
   apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply ArithmeticOrderDeductions.transitive;[|apply ArithmeticOrderDeductions.zero].
   eapply ArithmeticOrderDeductions.right_equality;[field F 6|exact (and_left _ _ _ max)].
 - pose proof (mv _ Raw) as raw;rewrite ArithmeticCheckerFacts.model_rename in raw.
   pose proof (mv _ M) as typed_model;rewrite TypingViews.model_ren in typed_model.
   pose proof (mv _ N) as ready;rewrite stop_ren in ready.
   pose proof (C 0 _ _ eq_refl) as fun0;pose proof (C 1 _ _ eq_refl) as arg.
   assert (neutral:derives J(inert (rn f V) (rn f H) (a 7))).
   { eapply StoppedHead.operator;[exact ready|apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 4 fun0)|
       apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 4 arg)|apply symmetry;field F 4]. }
   pose proof (change_env _ _ _ _ _ _ probe_grades _ _ _ _ ltac:(field F 2) fun0) as callee.
   pose proof (neutral_grade _ _ _ _ _ _ _ _ _ _ _ typed_model raw callee neutral) as zero.
   pose proof (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ raw (S 2 _ _ eq_refl)) as max.
   apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply ArithmeticOrderDeductions.transitive;[|apply ArithmeticOrderDeductions.zero].
   exact (ArithmeticOrderDeductions.right_equality _ _ _ _ zero (and_left _ _ _ max)).

 - eapply (changed J f (a 5) (a 6) (a 3) (a 4) (a 9) (a 10));[exact mv|field F 5|field F 3| | | |].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2;a 5;a 7;a 3;a 8]);[|exact (C 0 _ _ eq_refl)].
     repeat split;first [apply eq_reflexivity|field F 0|field F 1|field F 2|field F 4|field F 6|exact tt].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [a 0;a 3;a 9]);[|exact (C 1 _ _ eq_refl)].
     repeat split;first [field F 0|apply eq_reflexivity|exact tt].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [a 0;a 4;a 10]);[|exact (C 2 _ _ eq_refl)].
     repeat split;first [field F 0|apply eq_reflexivity|exact tt].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [a 0;a 6;a 9;a 10]);[|exact (C 3 _ _ eq_refl)].
     repeat split;first [field F 0|apply eq_reflexivity|exact tt].
Qed.
Print Assumptions inspect.
