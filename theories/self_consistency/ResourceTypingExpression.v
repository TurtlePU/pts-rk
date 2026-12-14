(** Output-neutral compilation of the independent resource checker.
    Parsing and candidate endpoint construction are EXTERNAL operations.
    No acceptance answer is tabulated: every syntactic comparison retains
    both raw operands, and every recursive premise contributes its expression.
    Native execution/transport must still consume the actual operation data. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping
  ResourceTypingBeta CheckerComparisons.
Import ListNotations.

Module ResourceTypingExpression.
Import ResourceTyping.ResourceTyping.
Module E := CheckerComparisons.CheckerComparisons.
Definition result := (context*code*E.Expr)%type.
Definition execute (p:option result) : option judgment :=
  match p with Some(G,A,e)=>if E.eval e then Some(G,A)else None|None=>None end.
Definition execute_args (p:option(context*E.Expr)) : option context :=
  match p with Some(G,e)=>if E.eval e then Some G else None|None=>None end.
Lemma comparison_exact x y : E.code_eqb x y=code_eqb x y.
Proof. apply Bool.eq_true_iff_eq;rewrite E.code_eqb_correct,code_eqb_exact;reflexivity. Qed.

Fixpoint type_expression A : E.Expr :=
  match A with
  | Atom NZero=>E.Truth true
  | Pair(Atom TPi)(Pair As B)=>E.Both(types_expression As)(type_expression B)
  | _=>E.Truth false end
with types_expression As : E.Expr :=
  match As with
  | Atom GEmpty=>E.Truth true
  | Pair(Atom GExtend)(Pair A As)=>E.Both(type_expression A)(types_expression As)
  | _=>E.Truth false end.
Lemma types_expression_exact : forall c,
  E.eval(type_expression c)=typeb c /\ E.eval(types_expression c)=typesb c.
Proof.
  fix IH 1;intro c;split.
  - destruct c as[t|h fields];[destruct t;reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    destruct fields as[t|As B];[reflexivity|].
    cbn;rewrite(proj2(IH As)),(proj1(IH B));reflexivity.
  - destruct c as[t|h fields];[destruct t;reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    destruct fields as[t|A As];[reflexivity|].
    cbn;rewrite(proj1(IH A)),(proj2(IH As));reflexivity.
Qed.

Fixpoint analyse_args (analyse:code->option result)(As ds:code){struct As}:option(context*E.Expr) :=
  match As,ds with
  | Atom GEmpty,Atom GEmpty=>Some([],E.Truth true)
  | Pair(Atom GExtend)(Pair A As'),Pair(Atom GExtend)(Pair d ds')=>
    match analyse d,analyse_args analyse As' ds' with
    | Some(G,T,e),Some(D,es)=>Some(G++D,E.Both(E.Both e(E.Compare T A))es)
    | _,_=>None end
  | _,_=>None end.

Fixpoint analyse selected {n}(M:Term nat n)(d:code){struct M}:option result :=
  match M with
  | 𝓤 r=>match d with Atom CSort=>Some([],ground,E.Compare(encode_nat r)(encode_nat selected))|_=>None end
  | var i=>match d with Pair(Atom CVar)A=>Some([(fin_number i,A)],A,type_expression A)|_=>None end
  | Π _ _=>None
  | lam ann body=>match d with Pair(Atom CAbstraction)p=>
      match analyse selected body p with Some(G,B,e)=>Some(outer G,arrow(bound G)B,e)|None=>None end
      |_=>None end
  | app f u=>match d with Pair(Atom CApplication)(Pair df ds)=>
      match analyse selected f df with
      | Some(G,Pair(Atom TPi)(Pair As B),e)=>
          match analyse_args(analyse selected u)As ds with
          | Some(D,es)=>Some(G++D,B,E.Both e es)|None=>None end
      | _=>None end
    |_=>None end
  end.

Lemma nat_comparison r s : E.code_eqb(encode_nat r)(encode_nat s)=Nat.eqb r s.
Proof.
  apply Bool.eq_true_iff_eq;rewrite E.code_eqb_correct,Nat.eqb_eq;split;[|intros->;reflexivity].
  intro H;pose proof(nat_roundtrip r) as Hr;rewrite H,nat_roundtrip in Hr;now inversion Hr.
Qed.

Lemma analyse_args_exact (f:code->option judgment)(g:code->option result) :
  (forall d,f d=execute(g d))->forall As ds,
  check_args f As ds=execute_args(analyse_args g As ds).
Proof.
  intro Hfg;fix IH 1;intros As ds.
  destruct As as[t|h fields].
  - destruct t;try reflexivity;destruct ds as[t|h a];[destruct t;reflexivity|reflexivity].
  - destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    destruct fields as[t|A As];[reflexivity|].
    destruct ds as[t|h fields];[reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    destruct fields as[t|d ds];[reflexivity|].
    cbn[check_args analyse_args];rewrite Hfg,IH.
    destruct(g d)as[[[G T]e]|],(analyse_args g As ds)as[[D es]|];cbn[execute execute_args E.eval];try reflexivity.
    + rewrite comparison_exact;destruct(E.eval e),(E.eval es),(code_eqb T A);reflexivity.
    + destruct(E.eval e);reflexivity.
Qed.

Theorem analyse_exact selected n(M:Term nat n) : forall d,
  infer selected M d=execute(analyse selected M d).
Proof.
  induction M as[n r|n D IHD B IHB|n i|n ann IHann b IHb|n f IHf u IHu];intro d.
  - destruct d as[t|h a];[destruct t;try reflexivity|reflexivity].
    cbn[infer analyse execute E.eval];now rewrite nat_comparison.
  - reflexivity.
  - destruct d as[t|h A];[reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    cbn[infer analyse execute];now rewrite(proj1(types_expression_exact A)).
  - destruct d as[t|h db];[reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    cbn[infer analyse];rewrite IHb.
    destruct(analyse selected b db)as[[[G A]e]|];cbn[execute];[destruct(E.eval e)|];reflexivity.
  - destruct d as[t|h fields];[reflexivity|].
    destruct h as[t|h a];[destruct t;try reflexivity|reflexivity].
    destruct fields as[t|df ds];[reflexivity|].
    cbn[infer analyse];rewrite IHf.
    destruct(analyse selected f df)as[[[G T]e]|];[|reflexivity].
    destruct T as[t|h fields].
    + destruct t;cbn[execute];destruct(E.eval e);reflexivity.
    + destruct h as[t|h a];[destruct t;try (cbn[execute];destruct(E.eval e);reflexivity)|cbn[execute];destruct(E.eval e);reflexivity].
      destruct fields as[t|As B];[cbn[execute];destruct(E.eval e);reflexivity|].
      cbn[execute];destruct(E.eval e)eqn:He.
      * cbn;rewrite(analyse_args_exact _ _ IHu).
        destruct(analyse_args(analyse selected u)As ds)as[[D es]|];cbn[execute execute_args E.eval];
          rewrite ?He;try reflexivity;destruct(E.eval es);reflexivity.
      * destruct(analyse_args(analyse selected u)As ds)as[[D es]|];cbn[execute E.eval];now rewrite ?He.
Qed.

Definition expression selected n source proof : E.Expr :=
  match decode_term source n with
  | Some M=>match analyse selected M proof with Some(_,_,e)=>e|None=>E.Truth false end
  | None=>E.Truth false end.
Theorem expression_exact selected n source proof :
  E.eval(expression selected n source proof)=valid selected n source proof.
Proof.
  unfold expression,valid,infer_raw;destruct(decode_term source n)as[M|];[|reflexivity].
  rewrite analyse_exact;destruct(analyse selected M proof)as[[[G A]e]|];cbn[execute E.eval];
    [destruct(E.eval e)|];reflexivity.
Qed.

Module B := ResourceTypingBeta.ResourceTypingBeta.
Definition reflexive_argument A :=
  E.Both(E.Both(type_expression A)(E.Compare A A))(E.Truth true).
Definition argument_expression e T A := E.Both e(E.Compare T A).
Definition duplicate_source A B R T U e f :=
  E.Both
    (E.Both(E.Both(type_expression(B.function_type A B R))
      (reflexive_argument A))(reflexive_argument B))
    (E.Both(argument_expression e T A)
      (E.Both(argument_expression f U B)(E.Truth true))).
Definition duplicate_target A B R T U e f :=
  E.Both
    (E.Both(type_expression(B.function_type A B R))
      (E.Both(argument_expression e T A)(E.Truth true)))
    (E.Both(argument_expression f U B)(E.Truth true)).

Theorem duplicate_analyse_input selected n(j:Fin n)(ann u:Term nat n)
  A B R d1 d2 G T e D U f :
  analyse selected u d1=Some(G,T,e)->analyse selected u d2=Some(D,U,f)->
  analyse selected(B.dup_redex j ann u)(B.dup_input A B R d1 d2)=
  Some(((fin_number j,B.function_type A B R)::G)++D,R,
    duplicate_source A B R T U e f).
Proof.
  intros H1 H2;unfold B.dup_redex,B.dup_body,B.dup_input.
  cbn[analyse rapp rabs rvar B.function_type arrow B.one B.two rcons rnil
    analyse_args bound outer fin_number List.app].
  rewrite H1,H2;cbn;rewrite !app_nil_r;reflexivity.
Qed.
Theorem duplicate_analyse_output selected n(j:Fin n)(u:Term nat n)
  A B R d1 d2 G T e D U f :
  analyse selected u d1=Some(G,T,e)->analyse selected u d2=Some(D,U,f)->
  analyse selected(B.dup_contractum j u)(B.dup_output A B R d1 d2)=
  Some(((fin_number j,B.function_type A B R)::G)++D,R,
    duplicate_target A B R T U e f).
Proof.
  intros H1 H2;unfold B.dup_contractum,B.dup_output.
  cbn[analyse rapp rvar B.function_type arrow B.one rcons rnil analyse_args fin_number List.app].
  rewrite H1;cbn;rewrite H2;cbn;rewrite !app_nil_r;reflexivity.
Qed.
Theorem erase_analyse_input selected n(j:Fin n)(ann u:Term nat n) R :
  analyse selected(B.erase_redex j ann u)(B.erase_input R)=
  Some([(fin_number j,R)],R,E.Both(type_expression R)(E.Truth true)).
Proof. reflexivity. Qed.
Theorem erase_analyse_output selected n(j:Fin n)R :
  analyse selected(var j)(rvar R)=Some([(fin_number j,R)],R,type_expression R).
Proof. reflexivity. Qed.

(** The only removed comparison has literally equal operands.  The two
    argument/type comparisons in [argument_expression] are not altered. *)
Definition reflexive_argument_reduced A :=
  E.Both(E.Both(type_expression A)(E.Truth true))(E.Truth true).
Definition duplicate_source_reduced A B R T U e f :=
  E.Both
    (E.Both(E.Both(type_expression(B.function_type A B R))
      (reflexive_argument_reduced A))(reflexive_argument_reduced B))
    (E.Both(argument_expression e T A)
      (E.Both(argument_expression f U B)(E.Truth true))).
Theorem reflexive_argument_faithful A :
  E.eval(reflexive_argument A)=E.eval(reflexive_argument_reduced A).
Proof. unfold reflexive_argument,reflexive_argument_reduced;cbn[E.eval];
  now rewrite E.code_eqb_reflexive. Qed.
Theorem duplicate_reflexive_specialization A B R T U e f :
  E.eval(duplicate_source A B R T U e f)=
  E.eval(duplicate_source_reduced A B R T U e f).
Proof. unfold duplicate_source,duplicate_source_reduced;cbn[E.eval];
  now rewrite !reflexive_argument_faithful. Qed.

Definition duplicate_factor A B R T U e f :=
  E.Both(E.Both(E.Both(type_expression A)(type_expression B))(type_expression R))
    (E.Both(argument_expression e T A)(argument_expression f U B)).
Theorem duplicate_source_factor A B R T U e f :
  E.eval(duplicate_source A B R T U e f)=E.eval(duplicate_factor A B R T U e f).
Proof.
  unfold duplicate_source,duplicate_factor,reflexive_argument,argument_expression;
  cbn[type_expression types_expression B.function_type B.one arrow rcons rnil E.eval].
  rewrite !E.code_eqb_reflexive.
  destruct(E.eval(type_expression A)),(E.eval(type_expression B)),(E.eval(type_expression R)),
    (E.eval e),(E.eval f),(E.code_eqb T A),(E.code_eqb U B);reflexivity.
Qed.
Theorem duplicate_target_factor A B R T U e f :
  E.eval(duplicate_target A B R T U e f)=E.eval(duplicate_factor A B R T U e f).
Proof.
  unfold duplicate_target,duplicate_factor,argument_expression;
  cbn[type_expression types_expression B.function_type B.one arrow rcons rnil E.eval].
  destruct(E.eval(type_expression A)),(E.eval(type_expression B)),(E.eval(type_expression R)),
    (E.eval e),(E.eval f),(E.code_eqb T A),(E.code_eqb U B);reflexivity.
Qed.
Theorem duplicate_expression_transport A B R T U e f :
  E.eval(duplicate_source A B R T U e f)=E.eval(duplicate_target A B R T U e f).
Proof. rewrite duplicate_source_factor,duplicate_target_factor;reflexivity. Qed.
Theorem erase_expression_transport e : E.eval(E.Both e(E.Truth true))=E.eval e.
Proof. cbn[E.eval];apply andb_true_r. Qed.

(** Provenance at the actual raw source/checker interface.  These hypotheses
    provide candidate analyses, never their truth or output acceptance. *)
Theorem expression_quote selected n(M:Term nat n)d :
  expression selected n(encode_term M)d=
  match analyse selected M d with Some(_,_,e)=>e|None=>E.Truth false end.
Proof. unfold expression;now rewrite term_roundtrip. Qed.
Theorem duplicate_source_provenance selected n(j:Fin n)(ann u:Term nat n)
  A B R d1 d2 G T e D U f :
  analyse selected u d1=Some(G,T,e)->analyse selected u d2=Some(D,U,f)->
  expression selected n(encode_term(B.dup_redex j ann u))(B.dup_input A B R d1 d2)=
    duplicate_source A B R T U e f.
Proof. intros H1 H2;rewrite expression_quote,
  (duplicate_analyse_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2);reflexivity. Qed.
Theorem duplicate_target_provenance selected n(j:Fin n)(u:Term nat n)
  A B R d1 d2 G T e D U f :
  analyse selected u d1=Some(G,T,e)->analyse selected u d2=Some(D,U,f)->
  expression selected n(encode_term(B.dup_contractum j u))(B.dup_output A B R d1 d2)=
    duplicate_target A B R T U e f.
Proof. intros H1 H2;rewrite expression_quote,
  (duplicate_analyse_output _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2);reflexivity. Qed.
Theorem erase_source_provenance selected n(j:Fin n)(ann u:Term nat n)R :
  expression selected n(encode_term(B.erase_redex j ann u))(B.erase_input R)=
    E.Both(type_expression R)(E.Truth true).
Proof. rewrite expression_quote,erase_analyse_input;reflexivity. Qed.
Theorem erase_target_provenance selected n(j:Fin n)R :
  expression selected n(encode_term(var j))(rvar R)=type_expression R.
Proof. rewrite expression_quote,erase_analyse_output;reflexivity. Qed.

Print Assumptions analyse_exact.
Print Assumptions expression_exact.
Print Assumptions duplicate_analyse_input.
Print Assumptions duplicate_analyse_output.
Print Assumptions duplicate_reflexive_specialization.
Print Assumptions duplicate_expression_transport.
Print Assumptions erase_analyse_input.
Print Assumptions erase_expression_transport.
Print Assumptions duplicate_source_provenance.
Print Assumptions duplicate_target_provenance.
Print Assumptions erase_source_provenance.

End ResourceTypingExpression.
