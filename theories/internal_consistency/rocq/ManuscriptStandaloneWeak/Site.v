(** Source registers 0..8 follow the original context-extension clause.
    Registers 9..16 name the subject, classifier, proof, height, their two
    shifted terms, the shifted declaration, and the second successor numeral. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationDepth Require SymbolicRules.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceTreeViews
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExistingRawSubstitution
 ArithmeticShiftCancellation ArithmeticCallArguments ArithmeticRawSubstitutionModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition regs (a:env) i:=if Nat.ltb i 9 then a i else Zero.
Definition orig (a:env):=tj(a 0)(a 1)(a 9)(a 10).
Definition decl (a:env):=tj(a 0)(a 1)(a 4)(unary TSort(a 5)).
Definition out (a:env):=tj(a 3)(binary GExtend(a 1)(a 4))(a 13)(a 14).
Definition height (a:env):=Add(Succ(a 8))(a 12).
Record rows G W R V H (a:env):Type:=Rows {
 dn:derives G(row W R Natural[a 0;a 2]); ctx:derives G(row W R Context[a 2;a 1]);
 sc:derives G(row W R Scope[a 2;a 4]); grade:derives G(row W R Natural[a 5;a 6]);
 ds:derives G(row W R Natural[a 3;Succ(a 2)]);
 dec:derives G(row W R Tree[a 7;decl a]); measured_decl:derives G(Depth.tree V H(a 7)(a 8));
 typing:derives G(row W R Tree[a 11;orig a]); measured:derives G(Depth.tree V H(a 11)(a 12));
 subject:derives G(row W R Scope[a 2;a 9]); classifier:derives G(row W R Scope[a 2;a 10]);
 left_shift:derives G(row W R Shift[Zero;a 9;a 13]);right_shift:derives G(row W R Shift[Zero;a 10;a 14]);
 decl_shift:derives G(row W R Shift[Zero;a 4;a 15]);inner_scope:derives G(row W R Scope[Succ(a 2);a 15]);
 dd:derives G(row W R Natural[a 16;Succ(Succ(a 2))])
}.
Set Implicit Arguments.
Arguments dn {_ _ _ _ _ _} _.
Arguments ctx {_ _ _ _ _ _} _.
Arguments sc {_ _ _ _ _ _} _.
Arguments grade {_ _ _ _ _ _} _.
Arguments ds {_ _ _ _ _ _} _.
Arguments dec {_ _ _ _ _ _} _.
Arguments measured_decl {_ _ _ _ _ _} _.
Arguments typing {_ _ _ _ _ _} _.
Arguments measured {_ _ _ _ _ _} _.
Arguments subject {_ _ _ _ _ _} _.
Arguments classifier {_ _ _ _ _ _} _.
Arguments left_shift {_ _ _ _ _ _} _.
Arguments right_shift {_ _ _ _ _ _} _.
Arguments decl_shift {_ _ _ _ _ _} _.
Arguments inner_scope {_ _ _ _ _ _} _.
Arguments dd {_ _ _ _ _ _} _.
Unset Implicit Arguments.
Lemma move G J f W R V H a (m:mv G J f)(D:rows G W R V H a):
 rows J(rename_term f W)(rename_term f R)(rename_term f V)(rename_term f H)(act f a).
Proof.
 destruct D;constructor;unfold orig,decl,Depth.tree,Depth.row in *;
 match goal with d:derives G _ |- _=>idtac end;
 repeat match goal with d:derives G ?F |- _=>let r:=fresh in pose proof(m _ d)as r;clear d;
   rewrite fact_rename in r;cbn [map rename_term]in r end;assumption.
Qed.
Lemma widen G W R W' R' V H a (src:derives G(model W R(Succ W)))(dst:derives G(model W' R'(Succ W')))
 (le:derives G(Le W W'))(D:rows G W R V H a):rows G W' R' V H a.
Proof. constructor.
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (dn D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (ctx D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (sc D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (grade D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (ds D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (dec D)).
 - exact((measured_decl D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (typing D)).
 - exact((measured D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (subject D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (classifier D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (left_shift D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (right_shift D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (decl_shift D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (inner_scope D)).
 - exact(ArithmeticModelCarrier.original_fact G W W' R R' _ _ le src dst (dd D)).
Qed.
Lemma fits G W R V H a (D:rows G W R V H a) i (idx:i<17):derives G(Le(a i)(Add W V)).
Proof.
 pose(w:=ArithmeticAdditionCancellation.extend_right G W V);pose(v:=ArithmeticDigitBounds.extend_left G W V).
 destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]];try lia.
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(dn D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(ctx D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(dn D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(ds D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(sc D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(grade D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(grade D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(dec D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(measured_decl D))v).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(subject D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(classifier D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(typing D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1(measured D))v).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2(left_shift D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2(right_shift D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2(decl_shift D))w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(dd D))w).
Qed.
