(** One numerical layer of space. Its premises mention only the finite
    models and their sizes. No pass row or evaluation history occurs. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticModelCarrier
 ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax ArithmeticScopeCarrier
 ArithmeticCallBounds ArithmeticCheckerRules ArithmeticGroundClauseConstruction ArithmeticCallSyntax ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Workspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation env:=(nat->term).
Local Abbreviation rn:=rename_term.
Definition move f (p:env) i:=rn f (p i).
(** 0,1 pass; 2,3 original service; 4,5 previous; 6,7 substitution; 8,9 next. *)
Record layer G (p:env) := {
 pass_model:derives G(table (p 0)(p 2)(p 3)(p 1));
 raw_model:derives G(old (p 2)(p 3));
 previous:derives G(old (p 4)(p 5));
 substitution_model:derives G(old (p 6)(p 7));
 destination:derives G(old (p 8)(p 9));
 successor_room:derives G(Le (Succ (p 4))(p 6));
 substitute_room:derives G(Le (ArithmeticRawSubstitutionModelSyntax.target (p 4))(p 6));
 scope_room:derives G(Le (ArithmeticScopeCarrier.scope_limit (p 6))(p 8));
 cost_room:derives G(Le (price (p 6))(p 8));
 pass_room:derives G(Le (price (p 8))(p 0));
 service_room:derives G(Le (p 8)(p 2))
}.
Arguments pass_model {G p}. Arguments raw_model {G p}. Arguments previous {G p}.
Arguments substitution_model {G p}. Arguments destination {G p}. Arguments successor_room {G p}.
Arguments substitute_room {G p}. Arguments scope_room {G p}. Arguments cost_room {G p}.
Arguments pass_room {G p}. Arguments service_room {G p}.
Definition move_layer G J f p (m:ArithmeticSourceModelWitnesses.extends G J f)(D:layer G p):layer J (move f p).
Proof.
 destruct D;constructor;unfold move;unfold old in *;
 repeat match goal with h:derives G ?A |- _=>
   let k:=fresh in pose proof(m A h)as k;clear h;cbn [rename_formula rename_term] in k;
   rewrite ?table_ren,?model_rename,?ArithmeticRawSubstitutionModelSyntax.target_rename,
     ?ArithmeticScopeCarrier.scope_limit_rename in k;unfold price in k;rewrite ?ArithmeticTermTowerBounds.iterate_rename in k end;
 assumption.
Qed.
Definition prev_sub G p (D:layer G p) := ArithmeticCallBounds.forget_successor _ _ _ (successor_room D).
Definition sub_dest G p (D:layer G p) := transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _) (cost_room D).
Definition prev_dest G p (D:layer G p) :=transitive _ _ _ _ (prev_sub _ _ D)(sub_dest _ _ D).
Definition dest_pass G p (D:layer G p) :=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _) (pass_room D).
Definition sub_raw G p (D:layer G p):=transitive _ _ _ _ (sub_dest _ _ D)(service_room D).
Definition prev_raw G p (D:layer G p):=transitive _ _ _ _ (prev_dest _ _ D)(service_room D).
Definition carry G B T W U op xs (M:derives G(old B T))(N:derives G(old W U))(C:derives G(Le B W))
 (X:derives G(fact T (Succ B) op xs)) := ArithmeticModelCarrier.original_fact G B W T U op xs C M N X.
Definition retain G p (D:layer G p) n x (h:derives G(sc (p 4)(p 5)n x)) :=
 carry _ _ _ _ _ Scope [n;x] (previous D) (destination D) (prev_dest _ _ D) h.
