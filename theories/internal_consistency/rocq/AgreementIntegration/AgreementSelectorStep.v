(** Apply either orientation of a genuine contextual step to a closed Church
    selector. Its scope is derived in the original model at a symbolic depth.
    The output stores the actual SAppLeft, EReduce and optional ESym rows. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticLogicalDeductions ArithmeticDigitBounds ArithmeticScopeWeakening ArithmeticTermTowerBounds.
From ManuscriptWeakHead Require Import TaggedSyntax.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows AgreementScope AgreementNames.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
Import ListNotations ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation price:=Workspace.price.
Definition component a i:=nth i a Zero.
Definition selector_at (i:select_type 0):=quoted_term (selector i).
Definition width n e s t selector:=Add(invoke Context [n;e;s;t])selector.
Definition lifted e sel:=unary EReduce(binary SAppLeft e sel).
Definition oriented (reverse:bool) (e:term):=if reverse then unary ESym e else e.
Definition source (reverse:bool) (s t:term):=if reverse then t else s.
Definition applied (operand:bool) t side:=
 if operand then binary TApp side t else binary TApp t side.
Definition applied_step (operand:bool) e side:=
 if operand then binary SAppRight side e else binary SAppLeft e side.
Theorem application_edge G V R m H n e s t side (operand rev:bool)
 (M:derives G(TypingProgram.model V R m H))
 (edge:derives G(fact H(Succ V)Context[n;e;s;t]))
 (sc:derives G(fact R m Scope[n;side]))
 (room:derives G(Le(price(price(price(width n e s t side))))V)):
 derives G(fact H(Succ V)Tree[n;oriented rev(unary EReduce(applied_step operand e side));
   applied operand (source rev s t) side;applied operand (source rev t s) side]).
Proof.
 set (b:=width n e s t side) in *.
 assert(field:forall j,derives G(Le(nth j [n;e;s;t] Zero)b)).
 { intro j;eapply ArithmeticOrderDeductions.transitive;[exact(ArithmeticCallBounds.call_field G Context [n;e;s;t] j)|apply ArithmeticAdditionCancellation.extend_right]. }
 assert(sel_size:derives G(Le side b))by apply ArithmeticDigitBounds.extend_left.
 assert(p2:derives G(Le(price(price b))V)) by (eapply ArithmeticOrderDeductions.transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|exact room]).
 assert(p1:derives G(Le(price b)V)) by (eapply ArithmeticOrderDeductions.transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|exact p2]).
 assert(child:EquationStorage.written G V H (price b)
 (if operand then right EquationProgram.app else left EquationProgram.app)
 (component(if operand then [n;side;e;s;t] else [n;e;s;t;side]))).
 { destruct operand;apply (EquationStorage.store _ _ _ _ _ _ _ _ M);
   [|exact p1|exact(and_intro _ _ _ edge (eq_reflexivity _ _))|exact(and_intro _ _ _ sc (eq_reflexivity _ _))
   | |exact p1|exact(and_intro _ _ _ edge (eq_reflexivity _ _))|exact(and_intro _ _ _ sc (eq_reflexivity _ _))];
   intros [|[|[|[|[|[|j]]]]]];cbn [component nth];
   first[exact(field 0)|exact(field 1)|exact(field 2)|exact(field 3)|exact sel_size|apply ArithmeticOrderDeductions.zero]. }

 pose (r:=component [n;applied_step operand e side;applied operand s side;applied operand t side]).
 assert(next:Workspace.small G r (price b)).
 { destruct operand;intros [|[|[|[|[|j]]]]];first[exact(EquationStorage.field _ _ _ _ _ _ child 0)|exact(EquationStorage.field _ _ _ _ _ _ child 1)|
   exact(EquationStorage.field _ _ _ _ _ _ child 2)|exact(EquationStorage.field _ _ _ _ _ _ child 3)|apply ArithmeticOrderDeductions.zero]. }
 assert (ctx : derives G (fact H (Succ V) Context [n;applied_step operand e side;applied operand s side;applied operand t side])).
 { destruct operand;exact(fst child). }
 pose proof(EquationStorage.store G V R m H (price b) reduce r M next p2
 (and_intro _ _ _ ctx(eq_reflexivity _ _))(eq_reflexivity _ _))as plus.
 destruct rev;[|exact(fst plus)].
 pose (rr:=component [n;unary EReduce(applied_step operand e side);applied operand s side;applied operand t side]).
 assert(last:Workspace.small G rr (price(price b))).
 { intros [|[|[|[|[|j]]]]];first[exact(EquationStorage.field _ _ _ _ _ _ plus 0)|exact(EquationStorage.field _ _ _ _ _ _ plus 1)|
   exact(EquationStorage.field _ _ _ _ _ _ plus 2)|exact(EquationStorage.field _ _ _ _ _ _ plus 3)|apply ArithmeticOrderDeductions.zero]. }
 exact(fst(EquationStorage.store G V R m H (price(price b)) sym rr M last room
 (and_intro _ _ _ (fst plus)(eq_reflexivity _ _))(eq_reflexivity _ _))).
Defined.
Theorem selector_step G V W R H n e s t (i:select_type 0)(rev:bool)
 (M:derives G(TypingProgram.model V R(Succ W)H))(raw:derives G(model W R(Succ W)))
 (edge:derives G(fact H(Succ V)Context[n;e;s;t])) :
 let sel:=selector_at i in let b:=width n e s t sel in
 derives G(Le(scope_width(code_size(encode_term(selector i))))W)->
 derives G(Le(invoke Scope [n;sel])W)->derives G(Le(price(price(price b)))V)->
 derives G(fact H(Succ V)Tree[n;oriented rev(lifted e sel);
                   binary TApp (source rev s t) sel;binary TApp (source rev t s) sel]).
Proof.
 intros sel b base address room.
 pose (sc0:=scope_row G _ W R raw base 0 (selector i) (Nat.le_refl _)).
 eapply (application_edge _ _ _ _ _ _ _ _ _ sel false rev M edge);[|exact room].
 exact (ArithmeticScopeWeakening.scope_weaken G W R Zero n sel raw (ArithmeticOrderDeductions.zero _ _) sc0 address).
Defined.
Print Assumptions application_edge.
Print Assumptions selector_step.
