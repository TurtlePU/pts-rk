(** Closed terms in the H signature expanded by constants are V^j(c).
    The two coordinates of c name an Ackermann representative. Applying
    the unary constructor increments the exponent and preserves the name. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Uniform Require Selector.
From UniformReadback Require Boundary.
From Hw Require Theories.
From UniformTarget Require Cut Partial Successor.
From UniformTest Require Hierarchy.
From UniformEmpty Require Carrier.
From UniformLogic Require Branch.
From HierarchyTest Require Graphs Language Replay.
Import ListNotations FirstOrder FunctionalSyntax Language.

Record name := Name {code:L.expr; top:L.expr; depth:L.expr}.
Definition application t := Name (code t) (top t) (L.Next (depth t)).
Definition default := Name (L.N 0) (L.N 0) (L.N 0).
Fixpoint term_code env (t:H.term) : name :=
 match t with H.Var i => env i | H.Fn1 0 u => application (term_code env u) | _ => default end.
Definition at_base p := same (depth p) (L.N 0).
Definition by_value p (f : L.expr -> statement) :=
 both (arrow (at_base p) (f (code p))) (arrow (notp (at_base p)) (f (top p))).
Definition named_equal p q := both (same (top p) (top q))
 (by_value p (fun x => by_value q (same x))).
Definition named_edge p q := both (entry (top p) (top p) (top q) (top q))
 (either (notp (at_base q)) (by_value p (fun x => entry x (top p) (code q) (top q)))).
Definition valid p := both (accepts (code p) (top p)) (good_name (depth p)).
Definition fresh i := Name (L.V i) (L.V (S i)) (L.V (S(S i))).
Definition all_names i p := all i (all (S i) (all (S(S i)) (arrow (valid (fresh i)) p))).
Fixpoint translate_term_model i env p :=
 match p with
 | H.Eq u w => named_equal (term_code env u) (term_code env w)
 | H.Rel2 0 u w => named_edge (term_code env u) (term_code env w)
 | H.Imp a b => arrow (translate_term_model i env a) (translate_term_model i env b)
 | H.Not a => notp (translate_term_model i env a)
 | H.All b => all_names i (translate_term_model (S(S(S i))) (push (fresh i) env) b)
 | _ => bot
 end.
Definition sentence p := read Carrier.cut (@L.empty 0) (translate_term_model 0 (fun _=>default) p).
Local Abbreviation tr env p := (read Carrier.cut env p).
Local Abbreviation a := (fresh 0).
Local Abbreviation z := (fresh 3).
Local Abbreviation w := (fresh 6).
Local Definition subset_at := all_names 6 (arrow (named_edge w (application a)) (named_edge w (application z))).
Local Definition rhs := notp (all_names 3 (notp (andp (named_edge z a) subset_at))).
Local Definition loop := named_edge (application a) (application a).
Local Definition test := andp (arrow loop rhs) (arrow rhs loop).
Lemma literal : translate_term_model 0 (fun _=>default) Hierarchy.claim = all_names 0 test.
Proof. reflexivity. Qed.

Theorem constructor_total {n} G (env:nat->term n) p (cl:derives G Cut.closure) :
 derives G (tr env (valid p)) -> derives G (tr env (valid (application p))).
Proof.
 intro ok;apply conjunction_intro;[eapply conjunction_left;exact ok|].
 eapply Cut.advance;[exact cl|eapply conjunction_right;exact ok].
Qed.
Local Lemma split_and {n} G (env:nat->term n) p q :
 derives G (tr env (andp p q)) -> derives G (tr env p) /\ derives G (tr env q).
Proof. apply Replay.split_negative_and. Qed.
Local Lemma witness_fails {n} G (env:nat->term n)
 (cl:derives G Cut.closure) (positive:derives G (neg (equal (successor (env 2)) zero)))
 (dz:derives G (tr env (valid z))) (za:derives G (tr env (named_edge z a)))
 (sub:derives G (tr env subset_at)) : derives G falsity.
Proof.
 pose proof (all_at G Carrier.cut env 6 _ (env 3) sub) as p.
 pose proof (all_at G Carrier.cut _ 7 _ (env 4) p) as q.
 pose proof (all_at G Carrier.cut _ 8 _ (successor (env 5)) q) as use.
 change (derives G (implication (tr env (valid (application z)))
  (implication (tr env (named_edge (application z) (application a)))
               (tr env (named_edge (application z) (application z)))))) in use.
 pose proof (implication_elim _ _ _ _ use (constructor_total G env z cl dz)) as compare.
 assert (mem:derives G (tr env (named_edge (application z) (application a)))).
 { apply conjunction_intro;[eapply conjunction_left;exact za|apply disjunction_left;exact positive]. }
 pose proof (implication_elim _ _ _ _ compare mem) as self.
 eapply implication_elim;[apply (Graphs.no_loop G (env 4) (env 4))|].
 eapply conjunction_left;exact self.
Qed.
Local Lemma up_closed {n} G : In (@Cut.closure n) G -> In (@Cut.closure (S n)) (map (frename fsucc) G).
Proof. intro i. rewrite <- (Successor.closure_ren (@fsucc n)). apply in_map,i. Qed.

Local Lemma negative_rhs {n} G (env:nat->term n)
 (cl:In Cut.closure G) (pos:derives G (neg (equal (successor (env 2)) zero))) :
 derives G (neg (tr env rhs)).
Proof.
 eapply implication_elim;[|exact pos]. apply implication_intro,implication_intro.
 eapply implication_elim;[apply Branch.here|].
 apply universal_intro,universal_intro,universal_intro,implication_intro,implication_intro.
 eapply (witness_fails _ (L.up (L.up (L.up env 3) 4) 5)).
 - apply hypothesis;right;right. apply up_closed,up_closed,up_closed. now right;right.
 - apply hypothesis;right;right. cbn [map]. right;now left.
 - apply Branch.under,Branch.here.
 - apply (proj1 (split_and _ _ _ _ (Branch.here _ _))).
 - apply (proj2 (split_and _ _ _ _ (Branch.here _ _))).
Qed.

Local Lemma line {n} G (env:nat->term n) (cl:In Cut.closure G) (active:derives G (tr env (valid a))) :
 derives G (tr env test).
Proof.
 assert (pos:derives G (neg (equal (successor (env 2)) zero))) by
   (apply Partial.nonzero;eapply conjunction_right;exact active).
 apply implication_intro. eapply implication_elim.
 - eapply implication_elim;[apply Branch.here|]. apply implication_intro,source_ex_falso.
   eapply implication_elim;[apply (Graphs.no_loop _ (env 1) (env 1))|eapply conjunction_left;apply Branch.here].
 - apply implication_intro,source_ex_falso. eapply implication_elim;
   [apply negative_rhs;[now right;right|apply Branch.under,Branch.under;exact pos]|apply Branch.here].
Qed.
Theorem continuing : derives [] (implication Selector.closed_branch (sentence Hierarchy.claim)).
Proof.
 unfold sentence;rewrite literal. apply implication_intro,universal_intro,universal_intro,universal_intro,implication_intro.
 apply line;[right;apply up_closed,up_closed,up_closed;now left|apply Branch.here].
Qed.
Definition combined := Branch.choose Selector.finite_branch Replay.stopped
  (conjunction Selector.closed_branch (sentence Hierarchy.claim)).
Theorem checked : Theories.check_proof Theories.TH Hierarchy.lines Hierarchy.claim = true /\ derives [] combined.
Proof.
 split;[apply Hierarchy.accepted|]. apply conjunction_intro.
 - exact Replay.finite_branch.
 - apply implication_intro.
   assert (cl : derives [neg Selector.finite_branch] Selector.closed_branch) by
     (eapply implication_elim;[apply Boundary.unless_stopped|apply Branch.here]).
   apply conjunction_intro;[exact cl|eapply implication_elim;[apply Branch.under;exact continuing|exact cl]].
Qed.
Print Assumptions constructor_total.
Print Assumptions continuing.
Print Assumptions checked.
