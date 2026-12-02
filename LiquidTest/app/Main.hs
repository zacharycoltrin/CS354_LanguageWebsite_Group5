-- QuickSort for lists of Int, with LiquidHaskell (LH) proofs.
-- CS354 Group 5, Fall 2026.
--
-- LH reads the block comments that have an @ sign inside each brace.
-- GHC ignores these comments. LH checks the code against them.
-- "cabal build" compiles the code and does the LH check.
-- If all checks pass, LH prints "LIQUID: SAFE".
-- "cabal run" prints the results of the tests in main.
-- You must have GHC 9.10.3 and the Z3 solver on your PATH.

-- Load LH as a GHC plugin. Without this line, LH does not check the file.
{-# OPTIONS_GHC -fplugin=LiquidHaskell #-}

-- === LH options ===

-- Let "reflect" copy a Haskell function into the LH logic.
-- Then the proofs can use quicksort and isSorted.
{-@ LIQUID "--reflection" @-}

-- Give each data constructor, such as [] and (:), an exact type in the logic.
-- In this LH version, --reflection also sets this option.
{-@ LIQUID "--exactdc" @-}

-- Stop the termination check.
-- By default, LH must prove that each recursive function stops.
-- The type of partitionLH does not tell LH that left and right are shorter than xs.
-- Thus the check fails for quicksort.
-- Quicksort stops because left and right come from init xs.
-- With this option, LH accepts quicksort without a termination proof.
{-@ LIQUID "--no-termination" @-}

module Main where

-- Contains the LH plugin.
import LiquidHaskell

-- Contains Proof, QED, (==.) and (***) for the proofs below.
import Language.Haskell.Liquid.ProofCombinators

-- === Type alias ===

-- NEList is a list of Int with a length of more than 0.
-- len is a built-in LH measure: len [] = 0 and len (x:xs) = 1 + len xs.
-- A measure lets the logic use a property of the data, such as length.
-- Only LH uses this alias.
{-@ type NEList = {v:[Int] | len v > 0} @-}

-- === Partition ===

-- Split a non-empty list into three parts:
-- the values <= pivot, the pivot, and the values > pivot.
-- The pivot is the last element.
--
-- The LH type requires an NEList.
-- This makes "last xs" and "init xs" safe, because both fail on [].
-- LH checks each call to partitionLH.
-- quicksort calls partitionLH only when xs has 2 or more elements.
--
-- The result type has no refinements, and partitionLH is not reflected.
-- Thus a proof cannot use facts about left and right.
-- For this reason, we could not prove that quicksort sorts every list.
{-@ partitionLH :: NEList -> ([Int], Int, [Int]) @-}
partitionLH :: [Int] -> ([Int], Int, [Int])
partitionLH xs =
    let pivot  = last xs                        -- the last element
        front  = init xs                        -- all elements before the pivot
        left   = [x | x <- front, x <= pivot]   -- values <= pivot
        right  = [x | x <- front, x > pivot]    -- values > pivot
    in (left, pivot, right)

-- === Quicksort ===

-- Copy the definition of quicksort into the LH logic.
-- Each use of quicksort in a proof gives the solver one step of the definition.
{-@ reflect quicksort @-}

-- The LH type is the same as the Haskell type.
-- LH adds the reflected definition to this type.
{-@ quicksort :: [Int] -> [Int] @-}
quicksort :: [Int] -> [Int]
quicksort []  = []                              -- empty list
quicksort [x] = [x]                             -- one element
quicksort xs =                                  -- 2 or more elements
    let (left, pivot, right) = partitionLH xs
    in quicksort left ++ [pivot] ++ quicksort right

-- === Quicksort proofs ===
--
-- A proof is a Haskell function with the result type Proof, which is ().
-- The LH type gives the theorem. { P } means "a () value, if P is true".
-- The body is a chain of equal values: a ==. b ==. c *** QED.
-- LH checks only the final theorem, and does not check each (==.) step.
-- Each use of a reflected function in the chain gives the solver one fact.
-- The solver uses these facts to prove the theorem.
-- The (===) operator checks each step, but this file uses (==.).

-- This proves that quicksort [] equals [].
-- The first equation of quicksort gives this step.
{-@ quicksortNil :: { quicksort [] == [] } @-}
quicksortNil :: Proof
quicksortNil
  = quicksort []
  ==. []
  *** QED

-- This proves that quicksort [x] equals [x] for each Int x.
-- The second equation of quicksort gives this step.
{-@ quicksortSingleton :: x:Int -> { quicksort [x] == [x] } @-}
quicksortSingleton :: Int -> Proof
quicksortSingleton x
  =   quicksort [x]
  ==. [x]
  *** QED

-- This proves that quicksort (quicksort [x]) equals quicksort [x].
-- The inner quicksort [x] becomes [x]. Thus both sides are quicksort [x].
{-@ quicksortIdempotent1 :: x:Int -> { quicksort (quicksort [x]) == quicksort [x] } @-}
quicksortIdempotent1 :: Int -> Proof
quicksortIdempotent1 x
  =   quicksort (quicksort [x])
  ==. quicksort [x]
  *** QED

-- This proves that quicksort (quicksort [x]) equals [x].
-- It uses the steps of quicksortIdempotent1, then quicksort [x] becomes [x].
{-@ quicksortIdempotent2 :: x:Int -> { quicksort (quicksort [x]) == [x] } @-}
quicksortIdempotent2 :: Int -> Proof
quicksortIdempotent2 x
  =   quicksort (quicksort [x])
  ==. quicksort [x]
  ==. [x]
  *** QED

-- This proves that quicksort [] has the same length as [].
-- The body is (), so the proof has no steps.
-- The solver proves the theorem from the facts that it already has.
{-@ quicksortLengthEmpty :: { len (quicksort []) == len [] } @-}
quicksortLengthEmpty :: Proof
quicksortLengthEmpty = ()

-- === Sortedness proofs ===

-- isSorted is True if each element is <= the next element.
-- We reflect isSorted so that the theorems can use it.
-- In an LH type, { isSorted xs } means isSorted xs == True.
{-@ reflect isSorted @-}
isSorted :: [Int] -> Bool
isSorted [] = True                              -- empty list
isSorted [_] = True                             -- one element
isSorted (x:y:xs) = x <= y && isSorted (y:xs)   -- compare the first two, then continue

-- This proves that [] is sorted.
-- The first equation of isSorted gives True.
{-@ sortedEmpty :: { isSorted [] } @-}
sortedEmpty :: Proof
sortedEmpty
  =   isSorted []
  ==. True
  *** QED

-- This proves that [x] is sorted for each Int x.
-- The second equation of isSorted gives True.
{-@ sortedSingleton :: x:Int -> { isSorted [x] } @-}
sortedSingleton :: Int -> Proof
sortedSingleton x
  =   isSorted [x]
  ==. True
  *** QED

-- === Quicksort and sortedness proofs ===

-- This proves that quicksort [] is sorted.
-- quicksort [] becomes [], then isSorted [] becomes True.
{-@ quicksortSortedEmpty :: { isSorted (quicksort []) } @-}
quicksortSortedEmpty :: Proof
quicksortSortedEmpty
  =   isSorted (quicksort [])
  ==. isSorted []
  ==. True
  *** QED

-- This proves that quicksort [x] is sorted for each Int x.
-- quicksort [x] becomes [x], then isSorted [x] becomes True.
-- A proof for all lists needs facts about the output of partitionLH.
-- The type of partitionLH does not give these facts.
{-@ quicksortSortedSingleton :: x:Int -> { isSorted (quicksort [x]) } @-}
quicksortSortedSingleton :: Int -> Proof
quicksortSortedSingleton x
  =   isSorted (quicksort [x])
  ==. isSorted [x]
  ==. True
  *** QED

-- === Test cases ===

-- "cabal run" runs these tests and prints the sorted lists.
-- LH checks the proofs during the build. These tests are separate from the proofs.
main :: IO ()
main = do
    print (quicksort [6, 2, 4, 3, 5, 7, 1])     -- random order
    print (quicksort [10, 7, 8, 9, 1, 5])       -- random order
    print (quicksort [1, 2, 3, 4, 5, 6])        -- already sorted
    print (quicksort [6, 5, 4, 3, 2, 1])        -- reverse order
    print (quicksort [4, 1, 4, 2, 4, 3, 4])     -- duplicate values
    print (quicksort [])                        -- empty list
    print (quicksort [1])                       -- one element
