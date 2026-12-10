# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229585 recurrence for width-seven three-colour arrays with one defect

## Original statement

    For each positive integer $n$, colour the cells of an $n\times 7$ array with colours $0,1,2$. Use zero-based indices $(i,j)$ for the cells. Join $(i,j)$ to $(i,j+1)$ and $(i,j+1)$ to $(i+1,j)$ whenever both cells are in the array. A bond is a defect if its two cells have the same colour.
    
    Read the cells row by row from top to bottom and left to right within each row. A colour may occur only after every smaller colour has already occurred. Let $a_n$ count the arrays satisfying this rule and having exactly one defect.
    
    Does the following integer identity hold for every $n\ge 9$?
    
    $$
    \begin{aligned}
    a_n={}&84a_{n-1}-2466a_{n-2}+31428a_{n-3}-206469a_{n-4}\\
         &+750384a_{n-5}-1513404a_{n-6}+1574640a_{n-7}-656100a_{n-8}.
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229585 (entry dated 26 September 2013), bibkey hardin2013a229585. FORMULA gives the empirical recurrence. The entry heading defines the count, and OFFSET is 1,1. TrureTuring registration #30580 specifies the starting index n = 9.

## Definitions and assumptions

    The width is fixed at $7$. Each displayed bond is counted once. Only the displayed horizontal and antidiagonal bonds are used. A colour need not occur. The sequence starts at $n=1$, and all arithmetic in the identity is in $\mathbb{Z}$.
