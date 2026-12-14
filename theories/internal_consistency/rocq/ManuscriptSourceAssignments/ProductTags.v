(** The two source products may carry different grade codes. The two
    decoded grade equalities suffice to construct substitution of their
    complete tagged subjects, including the two written sort fields. *)
From Stdlib Require Import List.
From ManuscriptSourceCoherence Require SubstituteNodes.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticSubstitutionConstructors
 ArithmeticSubstitutionBinaryConstructors ArithmeticNaturalInjectivity ArithmeticCallArguments ArithmeticCallCongruence
 ArithmeticCallBounds ArithmeticOrderDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation ranks a b := (ap (sort a) (sort b)).
Local Abbreviation cut W R k u s t := (row W R Substitute [k;u;s;t]).

Section Fields.
Variables (G:list formula) (W R B k u:term).
Context (raw:derives G(model W R(Succ W))) (room:derives G(Le(Workspace.price B)W))
 (ck:derives G(Le k B)) (cu:derives G(Le u B)) (code:derives G(row W R Code[u])).

Lemma components tag a b (size:derives G(Le(binary tag a b)B)) :
 (derives G(Le a B) * derives G(Le b B))%type.
Proof.
 split; eapply transitive; [exact (ArithmeticCallBounds.forget_successor _ _ _ (first_bound G tag a b))|exact size|
 exact (ArithmeticCallBounds.forget_successor _ _ _ (second_bound G tag a b))|exact size].
Qed.

Lemma sort_field a c i (left:derives G(row W R Natural[a;i])) (right:derives G(row W R Natural[c;i]))
 (size:derives G(Le(sort a)B)) : derives G(cut W R k u (sort a)(sort c)).
Proof.
 pose (eq := ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _ raw left right).
 pose (copy := ArithmeticSubstitutionConstructors.copy G false W R k u a i raw code left (eq_reflexivity _ _)
   (SubstituteNodes.address _ _ _ _ _ _ _ ck cu size size room)).
 eapply ArithmeticCallArguments.four_equal; [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity| |exact copy].
 unfold sort,unary; apply ArithmeticCallCongruence.pair_equal; [apply eq_reflexivity|exact eq].
Qed.

Theorem product a b c d i j A D A' D' v
 (na:derives G(row W R Natural[a;i])) (nc:derives G(row W R Natural[c;i]))
 (nb:derives G(row W R Natural[b;j])) (nd:derives G(row W R Natural[d;j]))
 (lift:derives G(row W R Shift[Zero;u;v]))
 (domain:derives G(cut W R k u A A')) (body:derives G(cut W R (Succ k) v D D'))
 (old:derives G(Le(prod a b A D)B)) (new:derives G(Le(prod c d A' D')B)) :
 derives G(cut W R k u (prod a b A D)(prod c d A' D')).
Proof.
 pose (old_domain := fst (components TPi (ap (ranks a b) A) D old)).
 pose (new_domain := fst (components TPi (ap (ranks c d) A') D' new)).
 pose (old_grades := fst (components TApp (ranks a b) A old_domain)).
 pose (new_grades := fst (components TApp (ranks c d) A' new_domain)).
 pose (pair := components TApp (sort a) (sort b) old_grades).
 pose (left := sort_field a c i na nc (fst pair)).
 pose (right := sort_field b d j nb nd (snd pair)).
 pose (stored := ArithmeticSubstitutionConstructors.node G AppNode W R k u u _ _ _ _ raw (eq_reflexivity _ _)
   left right (SubstituteNodes.address _ _ _ _ _ _ _ ck cu old_grades new_grades room)).
 pose (prefix := ArithmeticSubstitutionConstructors.node G AppNode W R k u u _ _ _ _ raw (eq_reflexivity _ _)
   stored domain (SubstituteNodes.address _ _ _ _ _ _ _ ck cu old_domain new_domain room)).
 exact (ArithmeticSubstitutionConstructors.node G PiNode W R k u v _ _ _ _ raw lift prefix body
   (SubstituteNodes.address _ _ _ _ _ _ _ ck cu old new room)).
Qed.
End Fields.
Print Assumptions product.
