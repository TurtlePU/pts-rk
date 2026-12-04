(** Removing the newest declaration recovers the old type, old grade and,
    at a positive index, the earlier lookup. Both tables are inverted. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticLookupViews ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses
 ArithmeticQuantifierBlocks ArithmeticDomainDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Ltac grade_fields F j:=let Q:=fresh in pose proof(F j)as Q;cbn [head_row grade_at nth snd] in Q;exact Q.
Lemma head_grade G V R m H E base g (M:derives G(TypingProgram.model V R m H))
 (L:derives G(lookup V H (TypingProgram.extend E base) Zero g)):derives G(Eq g base).
Proof.
 eapply(inspect _ _ _ _ _ grades _ _ _ grade_group grade_family M L).
 intros k ok;destruct k;cbn in ok;try solve [exfalso;intuition discriminate];intros J f a mv F C O.
 - pose proof(F 0)as e;cbn [head_row grade_at nth snd] in e;unfold TypingProgram.extend in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
   eapply transitivity;[apply symmetry;grade_fields F 2|exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ e)].
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|grade_fields F 1].
Qed.
Lemma tail_grade G V R m H E base i g (M:derives G(TypingProgram.model V R m H))
 (L:derives G(lookup V H (TypingProgram.extend E base) (Succ i) g)):derives G(lookup V H E i g).
Proof.
 eapply(inspect _ _ _ _ _ grades _ _ _ grade_group grade_family M L).
 intros k ok;destruct k;cbn in ok;try solve [exfalso;intuition discriminate];intros J f a mv F C O.
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;grade_fields F 1].
 - pose proof(F 0)as e;cbn [head_row grade_at nth snd] in e;unfold TypingProgram.extend in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
   unfold lookup;rewrite fact_rename.
   eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 2;a 3]);[|exact(C 0 _ _ eq_refl)].
   split;[exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ e)|split;[eapply imp_elim;[apply arithmetic,successor_injective|grade_fields F 1]|split;[grade_fields F 2|exact tt]]].
Qed.
Lemma head_type G W R D A B (M:derives G(model W R(Succ W)))
 (L:derives G(fact R(Succ W)Lookup [TypingProgram.extend D A;Zero;B])):derives G(fact R(Succ W)Shift [Zero;A;B]).
Proof.
 eapply or_elim;[exact(ArithmeticLookupViews.lookup_view _ _ _ _ _ _ _ M L)|eapply and_right,here|].
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
 apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;eapply and_left,here].
Qed.
Definition tail_type G W R D A i B Z (M:derives G(model W R(Succ W)))
 (L:derives G(fact R(Succ W)Lookup [TypingProgram.extend D A;Succ i;B]))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall old,
 derives J(fact(rn f R)(Succ(rn f W))Lookup [rn f D;rn f i;old])->
 derives J(fact(rn f R)(Succ(rn f W))Shift [Zero;old;rn f B])->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply or_elim;[exact(ArithmeticLookupViews.lookup_view _ _ _ _ _ _ _ M L)| |].
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply and_left,here].
 - eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
   eapply(use _ (fun i=>2+i) ltac:(intros X h;apply ArithmeticSourceModelWitnesses.under_block,under,h) (Var 1)).
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [rn (fun i=>2+i) D;Var 0;Var 1]);
     [|eapply and_left,and_right,here].
     split;[apply eq_reflexivity|split;[apply symmetry;eapply imp_elim;[apply arithmetic,successor_injective|eapply and_left,here]|split;[apply eq_reflexivity|exact tt]]].
   + eapply and_right,and_right,here.
Qed.
