(** Scope of the two actual tagger outputs at a single physical source rule.
    Binder grades are encoded terms in the full product and lambda marker. *)
From ManuscriptArithmeticElaboration Require Export LeafOccurrence.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage TagPackets.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticScopeConstructors
 ArithmeticStructuralCallBounds ArithmeticNumericConstructors ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition scoped V S n x := fact S (Succ V) Scope [n;x].
Definition pair V S n x h := And (scoped V S n x) (scoped V S n h).
Local Abbreviation num V S i v := (fact S (Succ V) Natural [i;v]).
Local Abbreviation fits G V n x := (derives G (Le (invoke Scope [n;x]) V)).

Lemma zero_row G B V S (raw : derives G (model V S (Succ V)))
 (space : derives G (Le (ArithmeticScopeCarrier.scope_limit B) V)) :
 derives G (num V S (nc 0) Zero).
Proof.
 apply ArithmeticNumericConstructors.zero; [exact raw|].
 eapply transitive; [|exact space].
 apply ArithmeticStructuralCallBounds.pair_monotone; [apply (ArithmeticTreeDeductions.numeral_order 1 2); lia|].
 apply ArithmeticStructuralCallBounds.pair_monotone; [apply zero|].
 apply ArithmeticStructuralCallBounds.pair_monotone; [apply zero|apply reflexive].
Qed.

Lemma left_room G V op n x y (paid : fits G V n (binary (tag op) x y)) : fits G V n x.
Proof. eapply transitive; [apply ArithmeticStructuralCallBounds.first_call|exact paid]. Qed.
Lemma right_room G V op n x y (paid : fits G V n (binary (tag op) x y)) : fits G V (next op n) y.
Proof. eapply transitive; [apply ArithmeticStructuralCallBounds.second_call|exact paid]. Qed.

Lemma grade_scope G V S n a b av bv (raw : derives G (model V S (Succ V)))
 (ga : derives G (num V S a av)) (gb : derives G (num V S b bv))
 (paid : fits G V n (grades a b)) : derives G (scoped V S n (grades a b)).
Proof.
 apply (ArithmeticScopeConstructors.node G AppNode); [exact raw| | |exact paid].
 - apply (ArithmeticScopeConstructors.leaf G false _ _ _ _ av raw ga); [apply eq_reflexivity|].
   exact (left_room _ _ AppNode _ _ _ paid).
 - apply (ArithmeticScopeConstructors.leaf G false _ _ _ _ bv raw gb); [apply eq_reflexivity|].
   exact (right_room _ _ AppNode _ _ _ paid).
Qed.

Definition child_scopes G V S n k (a:nat->term) : Type :=
 let both := fun depth x h => derives G (pair V S depth x h) in
 match k with
 | sort_case | variable_case => unit
 | product_case => (both n (a 9) (a 10) * both (Succ n) (a 11) (a 12))%type
 | lambda_case => (both n (a 11) (a 12) * both (Succ n) (a 13) (a 14))%type
 | application_case => (both n (a 9) (a 10) * both n (a 11) (a 12))%type
 | conversion_case => both n (a 9) (a 10)
 end.

Definition numbers G V S n k (a:nat->term) u v : Type :=
 let number := fun i x => derives G (num V S (a i) x) in
 match k with
 | sort_case => number 3 u
 | variable_case => (number 3 u * derives G (Le (Succ u) n))%type
 | product_case => (number 5 u * number 6 v)%type
 | lambda_case => (number 6 u * number 7 v)%type
 | application_case | conversion_case => unit
 end.

Theorem construct G B V S n k a u v (raw : derives G (model V S (Succ V)))
 (room : derives G (Le (ArithmeticScopeCarrier.scope_limit B) V)) (depth : derives G (Le n B))
 (full : derives G (Le (data k a) B)) (labels : derives G (Le (marks k a) B))
 (nums : numbers G V S n k a u v) (children : child_scopes G V S n k a) :
 derives G (pair V S n (data k a) (marks k a)).
Proof.
 pose (full_room := ArithmeticScopeCarrier.head_bound _ _ _ _ _ room depth full).
 pose (mark_room := ArithmeticScopeCarrier.head_bound _ _ _ _ _ room depth labels).
 destruct k.
 - apply and_intro.
   + exact (ArithmeticScopeConstructors.leaf G false _ _ _ _ u raw nums (eq_reflexivity _ _) full_room).
   + exact (ArithmeticScopeConstructors.leaf G false _ _ _ _ Zero raw (zero_row _ _ _ _ raw room) (eq_reflexivity _ _) mark_room).
 - destruct nums as [index bound]. apply and_intro; exact (ArithmeticScopeConstructors.leaf G true _ _ _ _ u raw index bound full_room).
 - destruct nums as [ga gb], children as [domain family]. apply and_intro; [|exact (ArithmeticScopeConstructors.leaf G false _ _ _ _ Zero raw (zero_row _ _ _ _ raw room) (eq_reflexivity _ _) mark_room)].
   pose (prefix := left_room _ _ PiNode _ _ _ full_room).
   eapply (ArithmeticScopeConstructors.node G PiNode); [exact raw| |exact (and_left _ _ _ family)|exact full_room].
   eapply (ArithmeticScopeConstructors.node G AppNode); [exact raw| |exact (and_left _ _ _ domain)|exact prefix].
   exact (grade_scope _ _ _ _ _ _ _ _ raw ga gb (left_room _ _ AppNode _ _ _ prefix)).
 - destruct nums as [ga gb], children as [domain body]. apply and_intro.
   + exact (ArithmeticScopeConstructors.node G LamNode _ _ _ _ _ raw (and_left _ _ _ domain) (and_left _ _ _ body) full_room).
   + eapply (ArithmeticScopeConstructors.node G LamNode); [exact raw| |exact (and_right _ _ _ body)|exact mark_room].
     exact (grade_scope _ _ _ _ _ _ _ _ raw ga gb (left_room _ _ LamNode _ _ _ mark_room)).
 - destruct children as [operator argument]. apply and_intro.
   + exact (ArithmeticScopeConstructors.node G AppNode _ _ _ _ _ raw (and_left _ _ _ operator) (and_left _ _ _ argument) full_room).
   + exact (ArithmeticScopeConstructors.node G AppNode _ _ _ _ _ raw (and_right _ _ _ operator) (and_right _ _ _ argument) mark_room).
 - exact children.
Qed.

Theorem from_children G Q H V S n k a u v
 (tagger : derives G (SubjectTags.model (Storage.ceiling Q) H))
 (root : derives G (Le (node k a) Q)) (prev : RuleStorage.previous G Q H k a)
 (raw : derives G (model V S (Succ V)))
 (room : derives G (Le (ArithmeticScopeCarrier.scope_limit (Storage.ceiling Q)) V))
 (depth : derives G (Le n (Storage.ceiling Q)))
 (nums : numbers G V S n k a u v) (children : child_scopes G V S n k a) :
 derives G (And (TagPackets.ready_formula Q H (node k a) (data k a) (marks k a))
                (pair V S n (data k a) (marks k a))).
Proof.
 pose (ready := RuleStorage.seal _ _ _ _ _ tagger root prev).
 apply and_intro; [exact (LeafOccurrence.formula_of _ _ _ _ _ _ ready)|].
 pose (r := RuleStorage.present _ _ _ _ _ _ ready).
 eapply construct; [exact raw|exact room|exact depth| | |exact nums|exact children].
 - apply ArithmeticDiscreteOrder.reflects; exact (field_bound _ _ _ _ _ 1 r).
 - apply ArithmeticDiscreteOrder.reflects; exact (field_bound _ _ _ _ _ 2 r).
Qed.
Print Assumptions construct.
Print Assumptions from_children.
