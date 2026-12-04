(** Written signed equations over symbolic erasures in the six-rule table.
    The storage ceiling is an elementary term of the displayed registers. *)
From Stdlib Require Export List Lia.
From PTSrk.SelfConsistency Require Export StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes
 ArithmeticOrderDeductions ArithmeticEquality.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Definition row V H n p x y:=fact H(Succ V) Tree[n;p;x;y].
Definition er V H n x u:=fact H(Succ V) Code[n;x;u].
Definition seed xs:=codes xs.
Definition price xs:=Workspace.price(seed xs).
Definition regs (xs:list term)i:=nth i xs Zero.
Lemma fits G xs:Workspace.small G (regs xs)(seed xs).
Proof. intro i;apply RuleStorage.component. Qed.
Lemma write G V R m H k xs (model:derives G(TypingProgram.model V R m H))
 (space:derives G(Le(price xs)V))(children:derives G(EquationRows.rows H(Succ V)(child k(regs xs))))
 (syntax:derives G(EquationRows.rows R m(EquationProgram.syntax k(regs xs)))):
 EquationStorage.written G V H(price xs) k(regs xs).
Proof. exact(EquationStorage.store _ _ _ _ _ _ _ _ model (fits G xs) space children syntax). Qed.
Lemma diagonal G V R m H n x (model:derives G(TypingProgram.model V R m H))
 (scope:derives G(fact R m Scope[n;x]))(space:derives G(Le(price[n;x])V)):
 derives G(row V H n(unary ERefl x)x x).
Proof. apply(fst(write G V R m H refl [n;x] model space (eq_reflexivity _ _) (and_intro _ _ _ scope (eq_reflexivity _ _)))). Qed.
Lemma reverse G V R m H n e x y (model:derives G(TypingProgram.model V R m H))
 (source:derives G(row V H n e x y))(space:derives G(Le(price[n;e;x;y])V)):
 derives G(row V H n(unary ESym e)y x).
Proof. apply(fst(write G V R m H sym [n;e;x;y] model space (and_intro _ _ _ source (eq_reflexivity _ _)) (eq_reflexivity _ _))). Qed.
Lemma join G V R m H n p q x mid y (model:derives G(TypingProgram.model V R m H))
 (left:derives G(row V H n p x mid))(right:derives G(row V H n q mid y))
 (space:derives G(Le(price[n;p;q;x;mid;y])V)):derives G(row V H n(binary ETrans p q)x y).
Proof. apply(fst(write G V R m H trans [n;p;q;x;mid;y] model space
 (and_intro _ _ _ left (and_intro _ _ _ right (eq_reflexivity _ _))) (eq_reflexivity _ _))). Qed.
Definition contraction A b u:=unary SContract(pair_term A(pair_term b u)).
Definition redex A b u:=binary TApp(binary TLam A b)u.
Definition beta_cost n A b u y:=Add(price[n;A;b;u;y])(price[n;contraction A b u;redex A b u;y]).
Theorem beta G V R m H n A b u y (model:derives G(TypingProgram.model V R m H))
 (a_scope:derives G(fact R m Scope[n;A]))(b_scope:derives G(fact R m Scope[Succ n;b]))
 (u_scope:derives G(fact R m Scope[n;u]))(red:derives G(fact R m Substitute[Zero;u;b;y]))
 (space:derives G(Le(beta_cost n A b u y)V)):
 derives G(row V H n(unary EReduce(contraction A b u))(redex A b u)y).
Proof.
 pose(first:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _) space).
 pose(second:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _) space).
 pose(step:=fst(write G V R m H contract [n;A;b;u;y] model first (eq_reflexivity _ _)
  (and_intro _ _ _ a_scope (and_intro _ _ _ b_scope (and_intro _ _ _ u_scope (and_intro _ _ _ red (eq_reflexivity _ _))))))).
 apply(fst(write G V R m H reduce [n;contraction A b u;redex A b u;y] model second
 (and_intro _ _ _ step (eq_reflexivity _ _))(eq_reflexivity _ _))).
Qed.
Print Assumptions diagonal.
Print Assumptions reverse.
Print Assumptions join.
Print Assumptions beta.
