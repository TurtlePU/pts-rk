(** The entire signed proof is replayed at the same number, with the
    actual endpoints, into prescribed original and six-rule tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptObservationCost Require Import RowInduction.
From ManuscriptSignedSubstitution Require Import Fold Window.
From ManuscriptPhysicalSigned Require Export PhysicalCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma build_case i:branch i.
Proof. destruct i;first[exact contract|apply left|apply right|apply refl|exact(one false)|exact(one true)|exact trans]. Qed.
Lemma head_case e i:Fold.value template e(output i Var)=
 goal e(kind(output i Var))(Var 0)(nth 1(EquationProgram.fields i Var)Zero)(nth 2(EquationProgram.fields i Var)Zero)(nth 3(EquationProgram.fields i Var)Zero).
Proof. destruct i;apply instance. Qed.
Lemma child_case G e i(I:Fold.values G template e(EquationProgram.child i Var)):
 forall j q,nth_error(EquationProgram.child i Var)j=Some q->derives G(cost e q).
Proof. destruct i;intros [|[|j]] q occ;cbn[EquationProgram.child nth_error]in occ;try discriminate;try(destruct j;discriminate);
 injection occ as <-;first[let h:=fresh in pose proof(fst I)as h;unfold Fold.value in h;cbn[fst snd]in h;rewrite instance in h;exact h|
 let h:=fresh in pose proof(fst(snd I))as h;unfold Fold.value in h;cbn[fst snd]in h;rewrite instance in h;exact h].
Qed.
Lemma cases:Fold.cases(Rows.setup Var)template.
Proof. intros i G e F regs kids ext head prior;rewrite Rows.setup_at in F;rewrite head_case;apply imp_intro.
 eapply(build_case i _ e Var).
 - apply under;exact F.
 - intros j op fs h;apply under;exact(ext j _ _ h).
 - intros j q h;apply under;exact(child_case G e i prior j q h).
 - apply here.
Qed.
Definition params O H W R B P V K U i:=nth i[O;H;W;R;B;P;V;K;U]Zero.
Theorem copy G b O H W R B P V K U n d x y
 (old:derives G(raw W R))(source:derives G(TypingProgram.model O R(Succ W)H))
 (dst:derives G(raw U P))(target:derives G(TypingProgram.model V P(Succ U)K))
 (room:derives G(Le(width U)V))(size:derives G(Le B U))(path:derives G(route W B U))(physical:derives G(Le(Add n d)B))
 (row:derives G(fact H(Succ O)(opcode_of b)[n;d;x;y])):
 derives G(fact K(Succ V)(opcode_of b)[n;d;x;y]).
Proof. pose(e:=params O H W R B P V K U).
 assert(F:derives G(Rows.setup e))by exact(and_intro _ _ _ (and_intro _ _ _ old(and_intro _ _ _ dst target))(and_intro _ _ _ room(and_intro _ _ _ size path))).
 pose proof(Fold.run G e b [n;d;x;y] template(Rows.setup Var)small cases eq_refl source
  ltac:(rewrite Rows.setup_at;exact F)row)as I;rewrite instance in I.
 exact(and_left _ _ _(imp_elim _ _ _ I physical)).
Qed.
Print Assumptions copy.
