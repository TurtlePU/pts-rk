(** Physical source registers follow the original clause schema. The two
    six-rule contexts are the tagged type telescope and the numeric telescope. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction TypingRows HeadFacts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags TagPackets RuleStorage Storage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Pricing Writes.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornProofs ArithmeticHornInstanceSyntax
 ArithmeticClauseInvariant ArithmeticCallSyntax ArithmeticSourceTreeInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation env xs:=(fun i=>nth i xs Zero).
Local Abbreviation raw W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation num W R a b:=(raw W R Natural[a;b]).
Local Abbreviation MX W R a b r:=(raw W R Maximum[Succ a;b;r]).
Local Abbreviation wf S H n D E:=(fact H(Succ S) Children[n;D;E]).
Local Abbreviation er S H n t x:=(fact H(Succ S) Code[n;t;x]).
Definition premises W R cl z:=ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R(Succ W))
 (map(subst_term z)(ArithmeticHornProofs.premises cl)).
Definition product_source z pd pf A ha B hb:=env[tj(z 0)(z 1)(binary TPi (z 4)(z 5))(sort(z 11));
 z 0;z 1;z 4;z 5;z 6;z 7;pd;pf;A;ha;B;hb].
Definition lambda_source z pd pf pb A ha t ht:=env[tj(z 0)(z 1)(lam(z 4)(z 6))(binary TPi (z 4)(z 5));
 z 0;z 1;z 4;z 5;z 6;z 7;z 8;pd;pf;pb;A;ha;t;ht].
Definition variable_source z c:=env[tj(z 0)(z 1)(var(z 4))(z 6);z 0;z 1;z 4;c].
Definition product_regs z D E A B x y:=env[z 2;D;E;z 6;z 7;A;B;z 8;z 9;z 10;z 11;x;y].
Definition lambda_regs z D E A t B p g:=env[z 2;D;E;z 7;z 8;A;t;B;p;z 9;z 10;g].
Definition variable_regs z D E T g:=env[z 2;D;E;z 4;z 5;T;g].
Definition linked Q tags k r V H L K n D E proof T g:=
 And(PhysicalWrites.tagged Q tags k r)(CertificateLabels.paired L K V H n D E proof
  (SubjectTags.data k r)(SubjectTags.marks k r)T g).
Local Ltac original h cl:=
 unfold premises in h;
 cbn [cl ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values] in h;
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map] in h;
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in h.
Local Ltac field H:=first[exact(and_left _ _ _ H)|let tail:=constr:(and_right _ _ _ H) in field tail].

Theorem product G z pd pf A ha B hb base Q tags W R V H L K D E x y
 (tagger:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (source_bound:derives G(Le(SubjectTags.node SubjectTags.product_case(product_source z pd pf A ha B hb))Q))
 (sources:RuleStorage.previous G Q tags SubjectTags.product_case(product_source z pd pf A ha B hb))
 (six:derives G(TypingProgram.model V R(Succ W)H))(labels:derives G(CertificateLabels.model L K))
 (vfit:derives G(Le(PhysicalWrites.width base)V))(lfit:derives G(Le(PhysicalWrites.width base)L))
 (regs:Workspace.small G(product_regs z D E A B x y)base)
 (facts:derives G(premises W R rule_product z))
 (ctx:derives G(wf V H (z 2)D E))(dom:derives G(er V H(z 2)A x))(cod:derives G(er V H(Succ(z 2))B y)):
 derives G(linked Q tags SubjectTags.product_case(product_source z pd pf A ha B hb)V H L K(z 2)D E
 (node CProduct[z 6;z 7;A;B])(sort(z 11))Zero).
Proof.
 apply and_intro;[exact(PhysicalWrites.source _ _ _ _ _ tagger source_bound sources)|].
 original facts rule_product.
 apply(PhysicalWrites.write G base W R V H L K SubjectTags.product_case(product_regs z D E A B x y)Zero Zero
 six labels vfit lfit regs(zero _ _)(zero _ _)).
 - repeat first[assumption|apply eq_reflexivity|apply and_intro].
 - repeat first[field facts|apply eq_reflexivity|apply and_intro].
 - apply eq_reflexivity.
Qed.

Theorem abstraction G z pd pf pb A ha t ht B proof g base Q tags W R V H L K D E
 (tagger:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (source_bound:derives G(Le(SubjectTags.node SubjectTags.lambda_case(lambda_source z pd pf pb A ha t ht))Q))
 (sources:RuleStorage.previous G Q tags SubjectTags.lambda_case(lambda_source z pd pf pb A ha t ht))
 (six:derives G(TypingProgram.model V R(Succ W)H))(labels:derives G(CertificateLabels.model L K))
 (vfit:derives G(Le(PhysicalWrites.width base)V))(lfit:derives G(Le(PhysicalWrites.width base)L))
 (regs:Workspace.small G(lambda_regs z D E A t B proof g)base)(hfit:derives G(Le ht base))
 (facts:derives G(premises W R rule_lambda z))(rank:derives G(MX W R(z 9)(z 10)g))
 (body:derives G(CertificateLabels.paired L K V H (Succ(z 2))(TypingProgram.extend D A)(TypingProgram.extend E (z 9))proof t ht B(z 10))):
 derives G(linked Q tags SubjectTags.lambda_case(lambda_source z pd pf pb A ha t ht)V H L K(z 2)D E
 (node CAbstraction[z 7;z 8;A;t;B;proof])(prod(z 7)(z 8)A B)g).
Proof.
 apply and_intro;[exact(PhysicalWrites.source _ _ _ _ _ tagger source_bound sources)|].
 original facts rule_lambda.
 apply(PhysicalWrites.write G base W R V H L K SubjectTags.lambda_case(lambda_regs z D E A t B proof g)ht Zero
 six labels vfit lfit regs hfit(zero _ _)).
 - apply and_intro;[exact(and_left _ _ _ body)|apply eq_reflexivity].
 - repeat first[exact rank|field facts|apply eq_reflexivity|apply and_intro].
 - apply and_intro;[exact(and_right _ _ _ body)|apply eq_reflexivity].
Qed.

Theorem variable G z wfcode T g base Q tags W R V H L K D E
 (tagger:derives G(SubjectTags.model(Storage.ceiling Q)tags))
 (source_bound:derives G(Le(SubjectTags.node SubjectTags.variable_case(variable_source z wfcode))Q))
 (six:derives G(TypingProgram.model V R(Succ W)H))(labels:derives G(CertificateLabels.model L K))
 (vfit:derives G(Le(PhysicalWrites.width base)V))(lfit:derives G(Le(PhysicalWrites.width base)L))
 (regs:Workspace.small G(variable_regs z D E T g)base)(facts:derives G(premises W R rule_variable z))
 (ctx:derives G(wf V H (z 2)D E))(index:derives G(HeadFacts.lookup V H E (z 5)g))
 (type:derives G(raw W R Lookup[D;z 5;T])):
 derives G(linked Q tags SubjectTags.variable_case(variable_source z wfcode)V H L K(z 2)D E
 (node CVar[z 4])T g).
Proof.
 apply and_intro;[exact(PhysicalWrites.source _ _ _ SubjectTags.variable_case _ tagger source_bound tt)|].
 original facts rule_variable.
 apply(PhysicalWrites.write G base W R V H L K SubjectTags.variable_case(variable_regs z D E T g)Zero Zero
 six labels vfit lfit regs(zero _ _)(zero _ _)).
 - repeat first[assumption|apply eq_reflexivity|apply and_intro].
 - repeat first[exact type|field facts|apply eq_reflexivity|apply and_intro].
 - apply eq_reflexivity.
Qed.
Print Assumptions product.
Print Assumptions abstraction.
Print Assumptions variable.
