(** Numerical grades in all sixteen original source clauses. Prices refer to
    the physical proof code, including the conclusion, rule and child list. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticSuccessorDeductions
 ArithmeticEquality ArithmeticMaximumFunctionality ArithmeticNumericFiniteModel ArithmeticSourceTreeInduction
 ArithmeticSourcePremiseInduction ArithmeticInductionSyntax ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticHornProofs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerRules.ArithmeticCheckerRules
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation guards W R cl := (ArithmeticClauseInvariant.values
 (ArithmeticHornInstanceSyntax.predicate R (Succ W)) (ArithmeticHornProofs.premises cl)).
Local Abbreviation num W R x y := (fact R (Succ W) Natural [x;y]).

Lemma number G W R x y (M:derives G(model W R(Succ W))) (N:derives G(num W R x y)):
 derives G(Le y x).
Proof. exact (ArithmeticNumericFiniteModel.natural_value_bound G R W x y M (and_left _ _ _ N)(and_right _ _ _ N)). Qed.

(** A maximum computed in a later model may use a different numeric decoder.
    Only the two literal grade codes and the physical cap have to agree. *)
Theorem maximum G W R a b i j r c
 (raw:derives G(model W R(Succ W))) (first:derives G(num W R a i)) (second:derives G(num W R b j))
 (maxrow:derives G(fact R(Succ W)Maximum[Succ i;j;r]))
 (left:derives G(Le(Succ a)c)) (right:derives G(Le b c)):derives G(Le r c).
Proof.
 apply (ArithmeticMaximumFunctionality.least _ _ _ _ _ (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ raw maxrow)).
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone, (number _ _ _ _ _ raw first)|exact left].
 - eapply transitive;[exact (number _ _ _ _ _ raw second)|exact right].
Qed.

(** Register numbers below belong to the original clauses. Depths and variable
    indices are included. The computed maximum of a product is serialized in
    the conclusion, even though its code is absent from the rule payload. *)
Definition decoded (tag:nat) : list nat := match tag with
 | 0 => [] | 1 => [2;6] | 2 | 3 => [2;5] | 4 => [2;8;9;10]
 | 5 => [2;9;10] | 6 => [2] | 7 => [2;8] | 8 | 9 | 10 => [2]
 | 11 => [2;10;11] | 12 => [2;10;11;12] | 13 => [2;11;12]
 | 14 => [2] | 15 => [2;9] | _ => [] end.
Definition strict_fields tag c := ArithmeticClauseInvariant.formulas
 (map (fun i=>Le(Succ(Var i))c) (decoded tag)).
Definition priced tag cl (sh:layout cl) := forall G e c cs,
 certificate G e -> derives G(Eq(pair_term(judgment sh)(pair_term(rule_code sh)cs))c) ->
 derives G(guards(e 0)(e 1)cl) -> derives G(strict_fields tag c).
Fixpoint prices tag cls: layouts cls -> Type := match cls return layouts cls -> Type with
 | []=>fun _=>unit
 | cl::cls=>fun shapes=>(priced tag cl (fst shapes) * prices (S tag) cls (snd shapes))%type end.

Local Ltac pick h := first [exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in pick t].
Local Ltac strict_part := lazymatch goal with
 | |- derives ?G (Le (Succ ?x) (pair_term ?l ?r)) =>
    first [exact (ArithmeticPairDeductions.left_bound G l r)|exact(ArithmeticPairDeductions.right_bound G l r)|
      eapply (transitive G (Succ x) l);[strict_part|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|
      eapply (transitive G (Succ x) r);[strict_part|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]]
 end.
Local Ltac limits e raw shape rows := lazymatch goal with |-derives ?G (Le (Succ ?v) ?c)=>
 let field code := let n:=fresh "numeric" in
   assert(n:derives G(num (e 0)(e 1) code v)) by pick rows;
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(number _ _ _ _ _ raw n)|];
   eapply right_equality;[exact shape|strict_part] in
 first [field (Var 0)|field (Var 4)|field (Var 5)|field (Var 6)|field (Var 7)|field (Var 8)|
        field (Var 9)|field (Var 10)|field (Var 11)|field (Var 13)] end.
Theorem original_prices : prices 0 ArithmeticCheckerRules.rules all_layouts.
Proof.
 cbn [ArithmeticCheckerRules.rules prices all_layouts fst snd];repeat split;try exact tt.
 all:intros G e c cs raw shape rows;
 cbn [judgment rule_code tj ej cj unary binary codes] in shape;
 cbn [strict_fields decoded map ArithmeticClauseInvariant.formulas];
 cbn [ArithmeticCheckerRules.rule_empty rule_extend rule_sort rule_variable rule_product rule_lambda rule_application
 rule_conversion rule_reflexivity rule_symmetry rule_transitivity rule_beta rule_product_equality rule_lambda_equality
 rule_application_equality rule_equality_conversion ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values] in rows;
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in rows;
 cbv beta iota zeta delta [tj ej cj unary binary codes] in shape;
 repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst in rows;
 repeat first [apply and_intro|apply eq_reflexivity|limits e raw shape rows].
Qed.

(** The original strict-source induction provides these prices for each
    clause occurrence. Its prior is still indexed by the physical code. *)
Fixpoint branches I A tag cls: layouts cls -> Type := match cls return layouts cls -> Type with
 |[]=>fun _=>unit |cl::cls=>fun shapes=>
 ((forall G e c cs, assumptions G A e -> certificate G e ->
 derives G(Eq(pair_term(judgment(fst shapes))(pair_term(rule_code(fst shapes))cs))c) ->
 derives G(source e c (judgment(fst shapes))) ->
 derives G(fact(e 1)(Succ(e 0))Children[cs;codes(subgoals(fst shapes))]) ->
 derives G(ArithmeticClauseInvariant.tests cl) -> derives G(guards(e 0)(e 1)cl) ->
 derives G(ArithmeticInductionSyntax.before(property I e)c) ->
 derives G(forest I e cs(subgoals(fst shapes))) -> derives G(strict_fields tag c) ->
 derives G(result I e c(judgment(fst shapes)))) * branches I A (S tag) cls (snd shapes))%type end.
Lemma adapt I A : forall cls tag shapes,prices tag cls shapes -> branches I A tag cls shapes ->
 cases_with_prior I A cls shapes.
Proof.
 induction cls as [|cl cls IH];intros tag shapes costs steps;[exact tt|]. split.
 - intros G e c cs ambient md shape src kids tests rows past forest0.
   apply (fst steps G e c cs ambient md shape src kids tests rows past forest0).
   exact (fst costs G e c cs md shape rows).
 - exact(IH (S tag)(snd shapes)(snd costs)(snd steps)).
Qed.
Theorem tree G I A e c j (small:bounded I) (step:branches I A 0 ArithmeticCheckerRules.rules all_layouts)
 (ambient:assumptions G A e)(raw:certificate G e)(proof:derives G(source e c j)):derives G(result I e c j).
Proof. exact(tree_with_prior G I A e c j small (adapt _ _ _ _ _ original_prices step) ambient raw proof). Qed.
Print Assumptions original_prices.
Print Assumptions maximum.
Print Assumptions tree.
