(** Physical quotation at the interface between native elaboration and the
    arithmetic six-rule checker. Contexts store the full type and its
    numerical grade in parallel. All six rules retain their actual children. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateSerialization ElementaryArithmeticSyntax
 ArithmeticCheckerProgram ArithmeticTreeCodes.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation PassMachine.
From ManuscriptArithmeticTerminal Require FreshTest.
From ManuscriptArithmeticTyping Require TypingProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition wire {n} (s:expr n) := literal (encode_term (full s)).
Definition erased {n} (s:expr n) := literal (encode_term (erase s)).
Definition type_context {n} (G:telescope n) : term :=
 (fix go n (D:telescope n) := match D with
 | ScopedEvaluation.empty=>atom GEmpty | ScopedEvaluation.extend P A _=>TypingProgram.extend (go _ P) (wire A) end) n G.
Definition grade_context {n} (G:telescope n) : term :=
 (fix go n (D:telescope n) := match D with
 | ScopedEvaluation.empty=>atom GEmpty | ScopedEvaluation.extend P _ a=>TypingProgram.extend (go _ P) (numeral a) end) n G.
Fixpoint certificate {n G s T g} (p:@judgment n G s T g) : term :=
 match p with
 | ax_sort _ i=>TypingProgram.node CSort [nc i]
 | ax_var _ i=>TypingProgram.node CVar [nc (fin_number i)]
 | ax_product _ a b A B=>TypingProgram.node CProduct [nc a;nc b;wire A;wire B]
 | intro_abs _ a b A s B body=>TypingProgram.node CAbstraction [nc a;nc b;wire A;wire s;wire B;certificate body]
 | elim_app _ a b A B f u fun0 arg=>TypingProgram.node CApplication
     [nc a;nc b;wire A;wire B;wire f;wire u;certificate fun0;certificate arg]
 | @convert _ _ _ A B _ J e=>TypingProgram.node CConversion [wire A;wire B;certificate J;literal (encode_equality (proj1_sig e))]
 end.
Definition quoted {n G s T g} (p:@judgment n G s T g) :=
 TypingProgram.typing (numeral n) (type_context G) (grade_context G) (certificate p) (wire s) (wire T) (numeral g).
Definition rule_of {n G s T g} (p:@judgment n G s T g) := match p with
 | ax_sort _ _=>TypingProgram.ax_sort | ax_var _ _=>TypingProgram.ax_var
 | ax_product _ _ _ _ _=>TypingProgram.ax_pi | intro_abs _ _ _ _ _ _ _=>TypingProgram.intro_lam
 | elim_app _ _ _ _ _ _ _ _ _=>TypingProgram.elim_app | convert _ _=>TypingProgram.conversion end.
Definition locals {n G s T g} (p:@judgment n G s T g) : list term := match p with
 | ax_sort _ i=>[nc i;numeral i]
 | ax_var D i=>[nc (fin_number i);numeral (fin_number i);wire (lookup D i);numeral (grade D i)]
 | ax_product _ a b A B=>[nc a;nc b;wire A;wire B;numeral a;numeral b;numeral (rank a b);nc (rank a b);erased A;erased B]
 | intro_abs _ a b A s B body=>[nc a;nc b;wire A;wire s;wire B;certificate body;numeral a;numeral b;numeral (rank a b)]
 | elim_app _ a b A B f u fun0 arg=>[nc a;nc b;wire A;wire B;wire f;wire u;certificate fun0;certificate arg;
     numeral a;numeral b;numeral (rank a b);wire (single B u)]
 | @convert _ _ t A B a J e=>[wire A;wire B;certificate J;literal (encode_equality (proj1_sig e));wire t;numeral a;erased A;erased B]
 end.
Definition registers {n G s T g} (p:@judgment n G s T g) i :=
 nth i (numeral n::type_context G::grade_context G::locals p) Zero.
Theorem head_agreement n G s T g (p:@judgment n G s T g) :
 TypingProgram.head_row (rule_of p) (registers p)=quoted p.
Proof. destruct p;reflexivity. Qed.
Definition typing_children {n G s T g} (p:@judgment n G s T g) := match p with
 | intro_abs _ _ _ _ _ _ body=>[quoted body] | elim_app _ _ _ _ _ _ _ f u=>[quoted f;quoted u]
 | convert J _=>[quoted J] | _=>[] end.
Definition select_typings (xs:list (opcode*list term)) := filter (fun q=>match fst q with Rule=>true|_=>false end) xs.
Theorem child_agreement n G s T g (p:@judgment n G s T g) :
 select_typings (TypingProgram.recursive_rows (rule_of p) (registers p))=typing_children p.
Proof. destruct p;reflexivity. Qed.
Theorem conversion_agreement n G t A B g (p:@judgment n G t A g) (e:conv A B) :
 let q:=convert p e in TypingProgram.recursive_rows (rule_of q) (registers q)=
 [quoted p;TypingProgram.er (numeral n) (wire A) (erased A);TypingProgram.er (numeral n) (wire B) (erased B);
  TypingProgram.raw_eq (numeral n) (literal (encode_equality (proj1_sig e))) (erased A) (erased B)].
Proof. reflexivity. Qed.
Theorem observed_universe n r : erased (@TaggedSyntax.sort n r)=FreshTest.sort_input (nc (TaggedSyntax.index r)).
Proof. reflexivity. Qed.
Theorem observed_fresh : erased ScopedEvaluation.X=FreshTest.var0.
Proof. reflexivity. Qed.
Print Assumptions head_agreement.
Print Assumptions child_agreement.
Print Assumptions conversion_agreement.
Print Assumptions observed_universe.
