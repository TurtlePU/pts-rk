From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms
  MM0SyntaxSoundness MM0NativeSyntax.
From PTSrk.MM0Compiler.Reader Require Import Ground.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax.

Definition reference := selected_rules all_axioms.
Definition universe := aH (EU EZ) (EU EZ).
Definition direct := Call 49 [EZ] [].
Definition reflexive := Call 20 [EU EZ] [].
Definition subject := Call 53 [EU EZ; EU EZ; EU EZ] [0;1].
Definition simple := Certificate reference universe [direct] 0.
Definition indirect := Certificate reference universe [direct; reflexive; subject] 2.
Definition native := Some (@𝓤 nat 0 0, @𝓤 nat 0 0).

Example two_derivations : read None simple = native /\ read (Some universe) indirect = native.
Proof. split; reflexivity. Qed.

Example swapped_premises :
  read None (Certificate reference universe
    [direct; reflexive; Call 53 [EU EZ; EU EZ; EU EZ] [1;0]] 2) = None.
Proof. reflexivity. Qed.

Example same_count_wrong_schema :
  read None (Certificate (rev reference) universe [direct] 0) = None.
Proof. reflexivity. Qed.

Example extra_axiom :
  read None (Certificate (reference ++ [mkPositiveRule [] [] universe]) universe [direct] 0) = None.
Proof. reflexivity. Qed.

Example wrong_root :
  read None (Certificate reference universe [direct;reflexive;subject] 1) = None.
Proof. reflexivity. Qed.

Example unknown_rule : read None (Certificate reference universe [Call 55 [] []] 0) = None.
Proof. reflexivity. Qed.

Example wrong_sort : read None (Certificate reference universe [Call 49 [ENil] []] 0) = None.
Proof. reflexivity. Qed.

Example ill_scoped : decode (aH (EV EZ) (EU EZ)) = None /\
  decode (aH (EU EZ) (ELam (EV EZ) (EV EZ))) = None /\
  read None (Certificate reference (aH (EV EZ) (EU EZ)) [direct] 0) = None.
Proof. repeat split; reflexivity. Qed.

Example future_ref : read None (Certificate reference universe
    [direct; reflexive; Call 53 [EU EZ; EU EZ; EU EZ] [0;3]; reflexive] 2) = None.
Proof. reflexivity. Qed.

Example pinned_other : read (Some (aH (EU (ES EZ)) (EU EZ))) indirect = None.
Proof. reflexivity. Qed.

Theorem literal_sound p requested m t : read requested p = Some (m,t) ->
  claim p = (PH,[quote_term m;quote_term t]) /\
  inhabited (MM0SyntaxSoundness.Derivation all_axioms (PH,[quote_term m;quote_term t])) /\
  @typ nat RankSorts 0 ε m t.
Proof.
  intro H; apply read_sound in H as [_ [_ [E [_ [D T]]]]].
  rewrite E in D; exact (conj E (conj D T)).
Qed.
Print Assumptions literal_sound.
