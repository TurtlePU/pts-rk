(** Replay a fixed finite observation using an object arithmetic storage term.
    The only original checker call here is the decoding of the zero index. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticSuccessorDeductions ArithmeticEquality ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFiniteComprehension
 ArithmeticHornInstanceSyntax ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticLocalAssignments
 ArithmeticRelativeHornConstruction ArithmeticRelativeHornSyntax ArithmeticHornProofs.
From PTSrk.FiniteObservations Require Import ObservationProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHornProofs.ArithmeticHornProofs.

Definition bits H n t := And (Le (Succ t) n) (ArithmeticFiniteComprehension.member H t).
Definition zero_index := invoke Natural [nc 0;Zero].
Record known (t : term) := build {
 reserve : term;
 realize : forall G V R m H, derives G (ObservationProgram.model V R m H) ->
     derives G (bits R m zero_index) -> derives G (Le reserve V) -> derives G (bits H (Succ V) t)
}.
Arguments reserve {t} _.
Arguments realize {t} _ {_ _ _ _ _} _ _ _.

Definition sum := fold_right Add Zero.
Lemma at_sum xs : forall i G, derives G (Le (nth i xs Zero) (sum xs)).
Proof.
 induction xs as [|a xs IH]; intros [|i] G; cbn [nth sum fold_right]; try apply zero.
 - apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive; [apply IH|apply ArithmeticDigitBounds.extend_left].
Defined.

Fixpoint forest (ts:list term) : Type :=
 match ts with []=>unit | t::rest=>(known t * forest rest)%type end.
Fixpoint storage ts : forest ts -> term := match ts return forest ts -> term with
 | []=>fun _=>Zero | _::tail=>fun rows=>Add (reserve (fst rows)) (storage tail (snd rows)) end.
Lemma forest_rows ts : forall (rows:forest ts) G V R m H,
 derives G (ObservationProgram.model V R m H) -> derives G (bits R m zero_index) ->
 derives G (Le (storage ts rows) V) ->
 derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate H (Succ V)) ts).
Proof.
 induction ts as [|t ts IH]; intros rows G V R m H M N P; cbn [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map].
 - apply eq_reflexivity.
 - rewrite ArithmeticHornInstanceSyntax.predicate_inst. apply and_intro.
   + eapply (realize (fst rows)); [exact M|exact N|eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|exact P]].
   + eapply (IH (snd rows)); [exact M|exact N|eapply transitive; [apply ArithmeticDigitBounds.extend_left|exact P]].
Defined.

Definition values xs i := nth i xs Zero.
Definition assigned r xs := ArithmeticLocalAssignments.assign (local_count (body r)) (values xs).
Definition target r xs := subst_term (assigned r xs) (head (body r)).
Definition inputs r xs := map (subst_term (assigned r xs)) (recursive r).
Definition others r xs := map (subst_term (assigned r xs)) (external r).

Lemma external_zero G R m ts (allowed:Forall (fun t=>t=zero_index) ts) (N:derives G (bits R m zero_index)) :
 derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R m) ts).
Proof.
 induction ts as [|t ts IH]; cbn [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map]; [apply eq_reflexivity|].
 rewrite ArithmeticHornInstanceSyntax.predicate_inst,(Forall_inv allowed).
 apply and_intro; [exact N|apply IH; exact (Forall_inv_tail allowed)].
Defined.

Definition instance r index xs (InProgram : nth_error ObservationProgram.program index = Some r)
 (Tests : guards (body r)=[]) (Only : Forall (fun t=>t=zero_index) (others r xs))
 (rows:forest (inputs r xs)) : known (target r xs).
Proof.
 set (p:=Add (target r xs) (Add (sum xs) (storage _ rows))).
 refine (build _ p _); intros G V R m H M N room.
 assert (tail : derives G (Le (Add (sum xs) (storage _ rows)) V))
   by (eapply transitive; [apply ArithmeticDigitBounds.extend_left|exact room]).
 eapply (ArithmeticRelativeHornConstruction.instance G ObservationProgram.program r index V R m H (Succ V)
    (values xs) (target r xs) InProgram M).
 - intros i _; eapply transitive; [apply at_sum|eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|exact tail]].
 - apply eq_reflexivity.
 - unfold ArithmeticClauseInvariant.tests; rewrite Tests; apply eq_reflexivity.
 - eapply forest_rows; [exact M|exact N|eapply transitive; [apply ArithmeticDigitBounds.extend_left|exact tail]].
 - exact (external_zero _ _ _ _ Only N).
 - apply ArithmeticSuccessorDeductions.successor_monotone; eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|exact room].
Defined.
Local Abbreviation proof op xs := (known (invoke op xs)).
Definition priced {t} (row : known t) p (E : reserve row = p) : known t.
Proof.
 refine (build _ p _); intros G V R m H M N B.
 apply (realize row M N); rewrite E; exact B.
Defined.
Local Ltac child_prices rows :=
  lazymatch rows with
  | tt => constr:(Zero)
  | (?child, ?rest) =>
      let tail := child_prices rest in constr:(Add (reserve child) tail)
  end.
Local Ltac use_rule r k xs children :=
  lazymatch goal with |- known ?t =>
    let children_cost := child_prices children in
    exact (priced (instance r k xs eq_refl eq_refl ltac:(repeat constructor) children)
                  (Add t (Add (sum xs) children_cost)) eq_refl)
  end.

Definition nil_domain : proof Context [atom GEmpty].
Proof. use_rule domain_nil 12 (@nil term) tt. Defined.
Definition ground : proof Scope [atom NZero].
Proof. use_rule form_ground 10 (@nil term) tt. Defined.
Definition cons_domain q qs (Q : proof Scope [q]) (S : proof Context [qs]) :
 proof Context [pair_term q qs].
Proof. use_rule domain_cons 13 [q;qs] (Q,(S,tt)). Defined.
Definition sort_leaf a E : proof Tree [a;E;unary TSort a;atom NZero;atom CSort].
Proof. use_rule sort_rule 0 [a;E] tt. Defined.
Definition in_head q qs : proof Maximum [pair_term q qs;q].
Proof. use_rule member_first 8 [q;qs] tt. Defined.
Definition at_zero E qs q (I : proof Maximum [qs;q]) : proof Lookup [binary GExtend E qs;Zero;q].
Proof. use_rule lookup_first 6 [qs;E;q] (I,tt). Defined.
Definition variable_zero a E q (I : proof Lookup [E;Zero;q]) :
 proof Tree [a;E;unary TVar (nc 0);q;atom CVar].
Proof. use_rule var_rule 1 [a;E;nc 0;q;Zero] (I,tt). Defined.
Definition nil_args a E u : proof Children [a;E;u;atom GEmpty;atom GEmpty].
Proof. use_rule args_nil 4 [a;E;u] tt. Defined.
Definition cons_args a E u q qs d ds (P : proof Tree [a;E;u;q;d]) (L : proof Children [a;E;u;qs;ds]) :
 proof Children [a;E;u;pair_term q qs;pair_term d ds].
Proof. use_rule args_cons 5 [a;E;u;q;qs;d;ds] (P,(L,tt)). Defined.
Definition app a E f u q qs d ds (F : proof Tree [a;E;f;pair_term qs q;d])
 (D : proof Context [qs]) (L : proof Children [a;E;u;qs;ds]) :
 proof Tree [a;E;binary TApp f u;q;pair_term qs (pair_term d ds)].
Proof. use_rule app_rule 3 [a;E;f;u;q;qs;d;ds] (D,(F,(L,tt))). Defined.
Definition lambda a E A s qs q d (B : proof Tree [a;binary GExtend E qs;s;q;d]) :
 proof Tree [a;E;binary TLam A s;pair_term qs q;unary CAbstraction d].
Proof. use_rule lam_rule 2 [a;E;A;s;qs;q;d] (B,tt). Defined.
Print Assumptions instance.
