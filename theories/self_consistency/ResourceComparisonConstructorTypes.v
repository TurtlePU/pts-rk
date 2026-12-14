(** Reuse the already checked comparison family while sorting constructor
    interfaces. The finite open template treats that family as a variable;
    original substitution supplies its actual closed program. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting Reduction Preservation Congruence.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceComparisonOperations NamedTemplates NamedBeta NamedAbstraction.
Import ListNotations.
Module ResourceComparisonConstructorTypes.
Import CommonCodes Core Structural ResourceComparisonOperations.ResourceComparisonOperations.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module NA := NamedAbstraction.NamedAbstraction.
Definition atom_target t q := npis atom_args
 (napps q[NClosed(BC.atom t);NVar 201;AtomZip t(NVar 201);Test t(NVar 201)]).
Definition atom_type t := close(atom_target t(NClosed trace))(ltac:(destruct t;reflexivity)).
Definition open_atom_type t : Term nat 1 :=
 match assemble(atom_target t(NVar 90))[90]with Some u=>u|None=>𝓤 0 end.
Lemma open_atom_sorted t : Typed(ε & trace_type)(open_atom_type t)(𝓤 8).
Proof. destruct t;RkCheck.certify_with 2048. Qed.
Lemma atom_sorted t : Typed ε(atom_type t)(𝓤 8).
Proof.
 pose proof(Typing.substitution_lemma RankSorts trace trace_type
  (open_atom_type t)(𝓤 8)(open_atom_sorted t)trace_sorted)as H.
 assert(E:NT.evaluate(atom_target t(NVar 90))(NT.singleton 90 trace)=Some(subst(open_atom_type t)trace)).
 { apply NT.evaluate_subst;destruct t;reflexivity. }
 assert(F:NT.evaluate(atom_target t(NVar 90))(NT.singleton 90 trace)=Some(atom_type t)).
 { rewrite(NT.evaluate_ext _ _ (NT.singleton 90 trace)(NT.update(NT.names [])90(lift_closed trace))).
   - rewrite <- NT.evaluate_substitute_named;destruct t;apply NT.close_evaluate.
   - intro x;unfold NT.singleton,NT.update,NT.names;rewrite lift_closed_zero;
     destruct(Nat.eqb x 90);reflexivity. }
 assert(Eq:atom_type t=subst(open_atom_type t)trace).
 { exact(f_equal(fun v=>match v with Some u=>u|None=>𝓤 0 end)(eq_trans(eq_sym F)E)). }
 exact(eq_rect _ (fun u=>Typed ε u(𝓤 8)) H _ (eq_sym Eq)).
Qed.

Definition pair_atom_target t q := npis pair_atom_args
 (napps q[BC.Node(NVar 201)(NVar 202);NClosed(BC.atom t);
  PairAtomZip t(NVar 201)(NVar 202);GT.F]).
Definition pair_atom_type t := close(pair_atom_target t(NClosed trace))(ltac:(destruct t;reflexivity)).
Definition open_pair_atom_type t : Term nat 1 :=
 match assemble(pair_atom_target t(NVar 90))[90]with Some u=>u|None=>𝓤 0 end.
Lemma open_pair_atom_sorted t : Typed(ε & trace_type)(open_pair_atom_type t)(𝓤 8).
Proof. destruct t;RkCheck.certify_with 2048. Qed.
Lemma pair_atom_sorted t : Typed ε(pair_atom_type t)(𝓤 8).
Proof.
 pose proof(Typing.substitution_lemma RankSorts trace trace_type
  (open_pair_atom_type t)(𝓤 8)(open_pair_atom_sorted t)trace_sorted)as H.
 assert(E:NT.evaluate(pair_atom_target t(NVar 90))(NT.singleton 90 trace)=Some(subst(open_pair_atom_type t)trace)).
 { apply NT.evaluate_subst;destruct t;reflexivity. }
 assert(F:NT.evaluate(pair_atom_target t(NVar 90))(NT.singleton 90 trace)=Some(pair_atom_type t)).
 { rewrite(NT.evaluate_ext _ _ (NT.singleton 90 trace)(NT.update(NT.names [])90(lift_closed trace))).
   - rewrite <- NT.evaluate_substitute_named;destruct t;apply NT.close_evaluate.
   - intro x;unfold NT.singleton,NT.update,NT.names;rewrite lift_closed_zero;
     destruct(Nat.eqb x 90);reflexivity. }
 assert(Eq:pair_atom_type t=subst(open_pair_atom_type t)trace).
 { exact(f_equal(fun v=>match v with Some u=>u|None=>𝓤 0 end)(eq_trans(eq_sym F)E)). }
 exact(eq_rect _ (fun u=>Typed ε u(𝓤 8)) H _ (eq_sym Eq)).
Qed.
Definition pair_constructor_args q := pair_args++
 [(209,napps q[NVar 201;NVar 203;NVar 205;NVar 207]);
  (210,napps q[NVar 202;NVar 204;NVar 206;NVar 208])].
Definition pair_target q := npis(pair_constructor_args q)
 (napps q[BC.Node(NVar 201)(NVar 202);BC.Node(NVar 203)(NVar 204);
  PairZip(NVar 201)(NVar 202)(NVar 203)(NVar 204)(NVar 205)(NVar 206);
  And(NVar 207)(NVar 208)]).
Definition pair_type := close(pair_target(NClosed trace))eq_refl.
Definition open_pair_type : Term nat 1 :=
 match assemble(pair_target(NVar 90))[90]with Some u=>u|None=>𝓤 0 end.
Lemma open_pair_sorted : Typed(ε & trace_type)open_pair_type(𝓤 9).
Proof. RkCheck.certify_with 4096. Qed.
Lemma pair_sorted : Typed ε pair_type(𝓤 9).
Proof.
 pose proof(Typing.substitution_lemma RankSorts trace trace_type
  open_pair_type(𝓤 9)open_pair_sorted trace_sorted)as H.
 assert(E:NT.evaluate(pair_target(NVar 90))(NT.singleton 90 trace)=Some(subst open_pair_type trace)).
 { apply NT.evaluate_subst;reflexivity. }
 assert(F:NT.evaluate(pair_target(NVar 90))(NT.singleton 90 trace)=Some pair_type).
 { rewrite(NT.evaluate_ext _ _ (NT.singleton 90 trace)(NT.update(NT.names [])90(lift_closed trace))).
   - rewrite <- NT.evaluate_substitute_named;apply NT.close_evaluate.
   - intro x;unfold NT.singleton,NT.update,NT.names;rewrite lift_closed_zero;
     destruct(Nat.eqb x 90);reflexivity. }
 assert(Eq:pair_type=subst open_pair_type trace).
 { exact(f_equal(fun v=>match v with Some u=>u|None=>𝓤 0 end)(eq_trans(eq_sym F)E)). }
 exact(eq_rect _ (fun u=>Typed ε u(𝓤 9)) H _ (eq_sym Eq)).
Qed.
End ResourceComparisonConstructorTypes.
Print Assumptions ResourceComparisonConstructorTypes.atom_sorted.
Print Assumptions ResourceComparisonConstructorTypes.pair_atom_sorted.
Print Assumptions ResourceComparisonConstructorTypes.pair_sorted.
