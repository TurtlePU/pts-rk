(** The seven tag-carrying typing ports on their literal original clauses.
    Under a binder the selected domain wire and decoded grade extend the
    two actual transformed telescopes. *)
From ManuscriptFinalChildStrong Require Run Carry.
From ManuscriptWholePair Require Children.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation sort:= (unary TSort).
Local Abbreviation ext:=TypingProgram.extend.
Definition product_domain G e c v a b Z world asked site guard calls use :=
 Run.same_depth G e c v SubjectTags.product_case a b 0 0 9 10 (a 4)(sort(a 6))Z
 Children.product_domain world asked site guard calls
 (Carry.same_label G e c v _ a b 0 (a 4)(sort(a 6)) site(eq_reflexivity _ _))use.
Definition lambda_domain G e c v a b Z world asked site guard calls use :=
 Run.same_depth G e c v SubjectTags.lambda_case a b 0 0 11 12 (a 4)(sort(a 7))Z
 Children.lambda_domain world asked site guard calls
 (Carry.same_label G e c v _ a b 0 (a 4)(sort(a 7)) site(eq_reflexivity _ _))use.
Definition application_function G e c v a b Z world asked site guard calls use :=
 Run.same_depth G e c v SubjectTags.application_case a b 0 0 9 10 (a 6)(binary TPi(a 4)(a 5))Z
 Children.application_function world asked site guard calls
 (Carry.same_label G e c v _ a b 0 (a 6)(binary TPi(a 4)(a 5)) site(eq_reflexivity _ _))use.
Definition application_operand G e c v a b Z world asked site guard calls use :=
 Run.same_depth G e c v SubjectTags.application_case a b 1 1 11 12 (a 7)(a 4)Z
 Children.application_operand world asked site guard calls
 (Carry.same_label G e c v _ a b 1 (a 7)(a 4) site(eq_reflexivity _ _))use.
Definition conversion_subject G e c v a b Z world asked site guard calls use :=
 Run.same_depth G e c v SubjectTags.conversion_case a b 0 0 9 10 (a 4)(a 5)Z
 Children.conversion_subject world asked site guard calls
 (Carry.same_label G e c v _ a b 0 (a 4)(a 5) site(eq_reflexivity _ _))use.

Definition product_family G e c v a b g Z world asked site guard calls prefix account use :=
 Run.at_prefix G e c v SubjectTags.product_case a b 1 1 11 12 (a 3)(binary GExtend(a 1)(a 4))(a 5)(sort(a 7))
 (Succ(a 2))(ext(v 7)(b 9))(ext(v 8)g)Z Children.product_family world asked site guard calls
 (eq_reflexivity _ _) prefix account use.
Definition lambda_body G e c v a b g Z world asked site guard calls prefix account use :=
 Run.at_prefix G e c v SubjectTags.lambda_case a b 2 1 13 14 (a 3)(binary GExtend(a 1)(a 4))(a 6)(a 5)
 (Succ(a 2))(ext(v 7)(b 11))(ext(v 8)g)Z Children.lambda_body world asked site guard calls
 (eq_reflexivity _ _) prefix account use.
Print Assumptions application_function.
Print Assumptions conversion_subject.
Print Assumptions product_family.
Print Assumptions lambda_body.
